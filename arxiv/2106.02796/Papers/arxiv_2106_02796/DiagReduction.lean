module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2106_02796.Defs
public import Papers.arxiv_2106_02796.Schur

import PaperLib.Analysis.Matrix.BhatiaDavis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Orthogonal Diagonalization of `Wᵀ K W` (`opti.tex:160-200`)

This module formalizes the first step of Theorem 1 (`thm:diagisoptimal`) in Section 2.1
(`opti.tex`):
for any encoder `W`, orthogonally diagonalizing the symmetric positive-semidefinite matrix
`Wᵀ K W = V diag(μ) Vᵀ` and replacing `W` with `W̃ = W * V` yields:

1. `W̃ᵀ K W̃ = diagonal μ` (`posSemidef_gram`) is diagonal with `latentVariances K W̃ = μ`.
2. `mmseObj K noiseVar (W * V) = mmseObj K noiseVar W` for every orthogonal matrix `V` (for all
   positive-semidefinite `K` and `0 < noiseVar`).
3. `MajorizedBy (latentVariances K W) (latentVariances K (W * V))` via Schur's theorem
   (`Matrix.re_diag_mul_diagonal_mul_star_mem_convexHull`), so any Schur-concave rate constraint
   `ρ` preserves feasibility (`IsRateFeasible K ρ R (W * V)`).
4. **Strict diagonalization at optimality**: when `K.PosDef`, `0 < noiseVar`, `ρ` is strictly
   Schur-concave and continuous on `nonnegOrthant d`, any optimal encoder `W` must already satisfy
   `Wᵀ * K * W = diagonal (latentVariances K W)`.
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Filter Finset Matrix TauCeti
open scoped Matrix Topology

section OrthogonalInvariance

/-- Any orthogonal matrix `V` (`V * Vᵀ = 1`, `Vᵀ * V = 1`) preserves `mmseObj K noiseVar` under
right multiplication `W ↦ W * V`, for every `K.PosSemidef` and `0 < noiseVar`. -/
theorem mmseObj_mul_orthogonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) (W V : Matrix (Fin d) (Fin d) ℝ)
    (hV₁ : V * Vᵀ = 1) (hV₂ : Vᵀ * V = 1) :
    mmseObj K noiseVar (W * V) = mmseObj K noiseVar W := by
  set A := Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := capacitance_posDef hK hσ W
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hcap : (W * V)ᵀ * K * (W * V) + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Vᵀ * A * V := by
    calc (W * V)ᵀ * K * (W * V) + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
        = Vᵀ * (Wᵀ * K * W) * V + noiseVar • (Vᵀ * V) := by
          rw [hV₂, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) * V := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
  have hinv : (Vᵀ * A * V)⁻¹ = Vᵀ * A⁻¹ * V := Matrix.inv_eq_right_inv <| by
    calc (Vᵀ * A * V) * (Vᵀ * A⁻¹ * V)
        = Vᵀ * A * (V * Vᵀ) * A⁻¹ * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (A * A⁻¹) * V := by rw [hV₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one, hV₂]
  have hquad : K * (W * V) * ((W * V)ᵀ * K * (W * V) + noiseVar • 1)⁻¹ * (W * V)ᵀ * K =
      K * W * A⁻¹ * Wᵀ * K := by
    rw [hcap, hinv, Matrix.transpose_mul]
    calc K * (W * V) * (Vᵀ * A⁻¹ * V) * (Vᵀ * Wᵀ) * K
        = K * W * (V * Vᵀ) * A⁻¹ * (V * Vᵀ) * Wᵀ * K := by simp only [Matrix.mul_assoc]
      _ = K * W * A⁻¹ * Wᵀ * K := by simp only [hV₁, Matrix.mul_one, Matrix.mul_assoc]
  rw [mmseObj_def, hquad, mmseObj_def]

/-- Positive semidefiniteness of `Wᵀ * K * W` when `K.PosSemidef`. -/
theorem posSemidef_gram {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ) : (Wᵀ * K * W).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same W

/-- Orthogonal matrix diagonalizing `Wᵀ * K * W` for positive-semidefinite `K`. -/
noncomputable def gramOrthogonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((posSemidef_gram hK W).isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)

theorem gramOrthogonal_mem_unitaryGroup {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) :
    gramOrthogonal hK W ∈ Matrix.unitaryGroup (Fin d) ℝ :=
  ((posSemidef_gram hK W).isHermitian.eigenvectorUnitary).2

theorem gramOrthogonal_mul_transpose {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    gramOrthogonal hK W * (gramOrthogonal hK W)ᵀ = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp (gramOrthogonal_mem_unitaryGroup hK W)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU

theorem gramOrthogonal_transpose_mul {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    (gramOrthogonal hK W)ᵀ * gramOrthogonal hK W = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (gramOrthogonal_mem_unitaryGroup hK W)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU

/-- Spectral factorization of `Wᵀ * K * W` by `gramOrthogonal hK W`. -/
theorem gram_eq_gramOrthogonal_mul_diagonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) :
    Wᵀ * K * W = gramOrthogonal hK W *
      diagonal (posSemidef_gram hK W).isHermitian.eigenvalues * (gramOrthogonal hK W)ᵀ := by
  have hspec := (posSemidef_gram hK W).isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [gramOrthogonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.comp_id] using hspec

/-- Conjugating `W` on the right by `V = gramOrthogonal hK W` makes `(W * V)ᵀ * K * (W * V)`
diagonal with diagonal entries equal to the eigenvalues of `Wᵀ * K * W`. -/
theorem gram_mul_gramOrthogonal_eq_diagonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) :
    (W * gramOrthogonal hK W)ᵀ * K * (W * gramOrthogonal hK W) =
      diagonal (posSemidef_gram hK W).isHermitian.eigenvalues := by
  set V := gramOrthogonal hK W
  have hVtV : Vᵀ * V = 1 := gramOrthogonal_transpose_mul hK W
  calc (W * V)ᵀ * K * (W * V)
      = Vᵀ * (Wᵀ * K * W) * V := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Vᵀ * (V * diagonal (posSemidef_gram hK W).isHermitian.eigenvalues * Vᵀ) * V := by
        nth_rw 1 [gram_eq_gramOrthogonal_mul_diagonal hK W]
    _ = (Vᵀ * V) * diagonal (posSemidef_gram hK W).isHermitian.eigenvalues * (Vᵀ * V) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (posSemidef_gram hK W).isHermitian.eigenvalues := by
        rw [hVtV, Matrix.one_mul, Matrix.mul_one]

/-- `latentVariances K (W * gramOrthogonal hK W)` equals the eigenvalue tuple of `Wᵀ * K * W`. -/
theorem latentVariances_mul_gramOrthogonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) :
    latentVariances K (W * gramOrthogonal hK W) =
      (posSemidef_gram hK W).isHermitian.eigenvalues := by
  ext j
  rw [latentVariances_def, gram_mul_gramOrthogonal_eq_diagonal hK W, Matrix.diagonal_apply_eq]

/-- **Schur-Horn majorization of latent variances**: the diagonal of `Wᵀ * K * W` is majorized by
its eigenvalues (`latentVariances K (W * gramOrthogonal hK W)`). -/
theorem majorizedBy_latentVariances_mul_gramOrthogonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) :
    MajorizedBy (latentVariances K W) (latentVariances K (W * gramOrthogonal hK W)) := by
  set hM := (posSemidef_gram hK W).isHermitian
  set μ := hM.eigenvalues
  have hconv_mem : latentVariances K W ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) ↦ μ ∘ σ) := by
    have hsh := Matrix.re_diag_mul_diagonal_mul_star_mem_convexHull (𝕜 := ℝ)
      (gramOrthogonal_mem_unitaryGroup hK W) μ
    convert hsh using 1
    ext j
    have heq := congrFun (congrFun (gram_eq_gramOrthogonal_mul_diagonal hK W) j) j
    simpa [latentVariances_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using heq
  rw [latentVariances_mul_gramOrthogonal hK W]
  refine convexHull_min ?_ (convex_setOf_majorizedBy μ) hconv_mem
  rintro _ ⟨σ, rfl⟩
  exact (MajorizedBy.refl μ).comp_perm_left σ

/-- For any Schur-concave constraint `ρ` on `nonnegOrthant d`, replacing `W` by
`W * gramOrthogonal hK W` preserves `IsRateFeasible` and `mmseObj`. -/
theorem diag_replacement_feasible_and_mmse_eq {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {ρ : (Fin d → ℝ) → ℝ} (hρ : IsSchurConcaveOn (nonnegOrthant d) ρ) {R : ℝ}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : IsRateFeasible K ρ R W) :
    let W' := W * gramOrthogonal hK W
    IsRateFeasible K ρ R W' ∧
      mmseObj K noiseVar W' = mmseObj K noiseVar W ∧
      (W')ᵀ * K * W' = diagonal (latentVariances K W') := by
  set V := gramOrthogonal hK W
  refine ⟨?_, mmseObj_mul_orthogonal hK hσ W V
      (gramOrthogonal_mul_transpose hK W) (gramOrthogonal_transpose_mul hK W), ?_⟩
  · have hmaj := majorizedBy_latentVariances_mul_gramOrthogonal hK W
    have hv1 : latentVariances K W ∈ nonnegOrthant d := fun j ↦ latentVariances_nonneg hK W j
    have hv2 : latentVariances K (W * V) ∈ nonnegOrthant d :=
      fun j ↦ latentVariances_nonneg hK (W * V) j
    exact ((isSchurConcaveOn_iff.mp hρ) hv1 hv2 hmaj).trans hW
  · rw [gram_mul_gramOrthogonal_eq_diagonal hK W, latentVariances_mul_gramOrthogonal hK W]

end OrthogonalInvariance

section StrictDiagonalization

/-- If `decSort (latentVariances K W) = decSort (latentVariances K (W * gramOrthogonal hK W))`,
then `Wᵀ * K * W` is already diagonal (`Wᵀ * K * W = diagonal (latentVariances K W)`). -/
theorem gram_eq_diagonal_of_decSort_eq {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ)
    (heq : decSort (latentVariances K W) = decSort (latentVariances K (W * gramOrthogonal hK W))) :
    Wᵀ * K * W = diagonal (latentVariances K W) := by
  set M := Wᵀ * K * W
  have hM : M.IsHermitian := (posSemidef_gram hK W).isHermitian
  set μ := hM.eigenvalues
  set V := gramOrthogonal hK W
  have hV₂ : Vᵀ * V = 1 := gramOrthogonal_transpose_mul hK W
  rw [latentVariances_mul_gramOrthogonal hK W] at heq
  obtain ⟨σ, hσ_perm⟩ := decSort_eq_iff_exists_perm.mp heq
  have hdiag_sq : ∑ i : Fin d, (M i i) ^ 2 = ∑ i : Fin d, (μ i) ^ 2 := by
    calc ∑ i : Fin d, (M i i) ^ 2
        = ∑ i : Fin d, (μ (σ i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun hσ_perm i
          simpa [latentVariances_def, M] using congrArg (· ^ 2) hi
      _ = ∑ i : Fin d, (μ i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (μ i) ^ 2)
  have htr_M2 : (M ^ 2).trace = ∑ i : Fin d, (μ i) ^ 2 := by
    have hM_eq : Wᵀ * K * W = V * diagonal μ * Vᵀ := gram_eq_gramOrthogonal_mul_diagonal hK W
    have hM2 : M ^ 2 = V * diagonal (fun i ↦ (μ i) ^ 2) * Vᵀ := by
      calc M ^ 2 = (Wᵀ * K * W) * (Wᵀ * K * W) := pow_two M
        _ = (V * diagonal μ * Vᵀ) * (V * diagonal μ * Vᵀ) := by
            conv_lhs => rw [hM_eq]
        _ = V * (diagonal μ * (Vᵀ * V) * diagonal μ) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V * (diagonal μ * diagonal μ) * Vᵀ := by rw [hV₂, Matrix.mul_one]
        _ = V * diagonal (fun i ↦ (μ i) ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i; simp [sq]
    rw [hM2, Matrix.trace_mul_cycle, hV₂, Matrix.one_mul, Matrix.trace_diagonal]
  have hoff_sum : ∑ i : Fin d, (M i i) ^ 2 + ∑ i : Fin d, M.offDiagSqSum i = (M ^ 2).trace := by
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ i : Fin d, (M i i) ^ 2 + M.offDiagSqSum i = (M ^ 2) i i from fun i ↦ by
      simpa using hM.sq_diag_add_offDiagSqSum_eq_re_sq_diag i]
    rfl
  have hoff0 : ∑ i : Fin d, M.offDiagSqSum i = 0 := by linarith
  have hoff_each : ∀ i : Fin d, M.offDiagSqSum i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ M.offDiagSqSum_nonneg k).mp hoff0 i
      (Finset.mem_univ i)
  ext i j
  by_cases hij : i = j
  · subst hij; simp [latentVariances_def, M]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hrow0 : ∑ k ∈ Finset.univ.erase i, ‖M i k‖ ^ 2 = 0 := by
      simpa [Matrix.offDiagSqSum_def] using hoff_each i
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hj0 : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrow0 j hmem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

private lemma mmseObj_smul_eq_of_gram_diagonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {W : Matrix (Fin d) (Fin d) ℝ} {μ : Fin d → ℝ} (hdiag : Wᵀ * K * W = diagonal μ)
    (s : ℝ) :
    mmseObj K noiseVar (s • W) =
      K.trace - ∑ i : Fin d, (s ^ 2 / (s ^ 2 * μ i + noiseVar)) * (Wᵀ * (K * K) * W) i i := by
  have hμ : ∀ i, 0 ≤ μ i := fun i ↦ by
    have := latentVariances_nonneg hK W i
    rwa [latentVariances_def, hdiag, Matrix.diagonal_apply_eq] at this
  have hden : ∀ i, 0 < s ^ 2 * μ i + noiseVar := fun i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg s) (hμ i)) hσ
  have hcap : (s • W)ᵀ * K * (s • W) + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ) =
      diagonal (fun i ↦ s ^ 2 * μ i + noiseVar) := by
    calc (s • W)ᵀ * K * (s • W) + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
        = (s ^ 2) • (Wᵀ * K * W) + diagonal (fun _ ↦ noiseVar) := by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
            ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Pi.smul_def, smul_eq_mul, mul_one]
      _ = diagonal (fun i ↦ s ^ 2 * μ i + noiseVar) := by
          rw [hdiag, ← Matrix.diagonal_smul, Matrix.diagonal_add]; rfl
  have hinv : (diagonal (fun i ↦ s ^ 2 * μ i + noiseVar))⁻¹ =
      diagonal (fun i ↦ (s ^ 2 * μ i + noiseVar)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (hden i).ne')
  have htr : (K * (s • W) * ((s • W)ᵀ * K * (s • W) + noiseVar • 1)⁻¹ * (s • W)ᵀ * K).trace =
      ∑ i : Fin d, (s ^ 2 / (s ^ 2 * μ i + noiseVar)) * (Wᵀ * (K * K) * W) i i := by
    rw [hcap, hinv]
    have hscal : K * (s • W) * diagonal (fun i ↦ (s ^ 2 * μ i + noiseVar)⁻¹) * (s • W)ᵀ * K =
        (s ^ 2) • ((K * W) * diagonal (fun i ↦ (s ^ 2 * μ i + noiseVar)⁻¹) * (Wᵀ * K)) := by
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
        Matrix.mul_assoc]
    rw [hscal, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle]
    have hcyc : ((Wᵀ * K) * (K * W) * diagonal (fun i ↦ (s ^ 2 * μ i + noiseVar)⁻¹)).trace =
        ((Wᵀ * (K * K) * W) * diagonal (fun i ↦ (s ^ 2 * μ i + noiseVar)⁻¹)).trace := by
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    have htr_diag :
        ((Wᵀ * (K * K) * W) * diagonal (fun i ↦ (s ^ 2 * μ i + noiseVar)⁻¹)).trace =
          ∑ i : Fin d, (Wᵀ * (K * K) * W) i i * (s ^ 2 * μ i + noiseVar)⁻¹ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    rw [htr_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
    ring
  rw [mmseObj_def, htr]

private lemma gram_Ksq_diag_nonneg {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    0 ≤ (Wᵀ * (K * K) * W) i i := by
  have hK_symm : Kᵀ = K := hK.isHermitian
  have hpsd : (Wᵀ * (K * K) * W).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (K * W)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hK_symm,
      Matrix.mul_assoc] using h
  exact hpsd.diag_nonneg

private lemma exists_gram_Ksq_diag_pos {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ≠ 0) :
    ∃ i : Fin d, 0 < (Wᵀ * (K * K) * W) i i := by
  have hne : ∃ r i : Fin d, W r i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hW (Matrix.ext hall)
  obtain ⟨r, i, hri⟩ := hne
  refine ⟨i, ?_⟩
  have hcol : (fun k ↦ W k i) ≠ 0 := fun h0 ↦ hri (congrFun h0 r)
  have hpos : 0 < (fun k ↦ W k i) ⬝ᵥ (K *ᵥ fun k ↦ W k i) := by
    simpa using hK.re_dotProduct_pos hcol
  have hKcol : (K *ᵥ fun k ↦ W k i) ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hK_symm : Kᵀ = K := hK.isHermitian
  have hent : (Wᵀ * (K * K) * W) i i =
      (K *ᵥ fun k ↦ W k i) ⬝ᵥ (K *ᵥ fun k ↦ W k i) := by
    have heq : Wᵀ * (K * K) * W = (K * W)ᵀ * (K * W) := by
      rw [Matrix.transpose_mul, hK_symm]; simp only [Matrix.mul_assoc]
    rw [heq, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply]
  rw [hent]
  have hsq : (K *ᵥ fun k ↦ W k i) ⬝ᵥ (K *ᵥ fun k ↦ W k i) =
      ∑ s : Fin d, ((K *ᵥ fun k ↦ W k i) s) ^ 2 := by
    simp only [dotProduct, sq]
  rw [hsq]
  obtain ⟨s, hs⟩ : ∃ s, (K *ᵥ fun k ↦ W k i) s ≠ 0 := by
    by_contra h0; push Not at h0; exact hKcol (funext h0)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨s, Finset.mem_univ s, sq_pos_of_ne_zero hs⟩

/-- Strict MMSE decrease under scaling `t • W̃` (`1 < t`) when `W̃ ≠ 0`, `K.PosDef`,
`0 < noiseVar`, and `W̃ᵀ * K * W̃` is diagonal. -/
theorem mmseObj_smul_lt_of_gram_diagonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ≠ 0)
    {μ : Fin d → ℝ} (hdiag : Wᵀ * K * W = diagonal μ) {t : ℝ} (ht : 1 < t) :
    mmseObj K noiseVar (t • W) < mmseObj K noiseVar W := by
  have hWt := mmseObj_smul_eq_of_gram_diagonal hK.posSemidef hσ hdiag t
  have hW1 := mmseObj_smul_eq_of_gram_diagonal hK.posSemidef hσ hdiag 1
  rw [one_smul] at hW1
  rw [hWt, hW1]
  have hμ : ∀ i, 0 ≤ μ i := fun i ↦ by
    have := latentVariances_nonneg hK.posSemidef W i
    rwa [latentVariances_def, hdiag, Matrix.diagonal_apply_eq] at this
  have hterm_le : ∀ i : Fin d,
      ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 * μ i + noiseVar)) * (Wᵀ * (K * K) * W) i i ≤
        (t ^ 2 / (t ^ 2 * μ i + noiseVar)) * (Wᵀ * (K * K) * W) i i := by
    intro i
    refine mul_le_mul_of_nonneg_right ?_ (gram_Ksq_diag_nonneg hK.posSemidef W i)
    have ht2 : 1 < t ^ 2 := by nlinarith
    have hd1 : 0 < (1 : ℝ) ^ 2 * μ i + noiseVar := by linarith [hμ i]
    have hd2 : 0 < t ^ 2 * μ i + noiseVar :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg t) (hμ i)) hσ
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [hμ i]
  obtain ⟨i₀, hi₀⟩ := exists_gram_Ksq_diag_pos hK hW
  have hterm_lt : ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 * μ i₀ + noiseVar)) * (Wᵀ * (K * K) * W) i₀ i₀ <
      (t ^ 2 / (t ^ 2 * μ i₀ + noiseVar)) * (Wᵀ * (K * K) * W) i₀ i₀ := by
    refine mul_lt_mul_of_pos_right ?_ hi₀
    have ht2 : 1 < t ^ 2 := by nlinarith
    have hd1 : 0 < (1 : ℝ) ^ 2 * μ i₀ + noiseVar := by linarith [hμ i₀]
    have hd2 : 0 < t ^ 2 * μ i₀ + noiseVar :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg t) (hμ i₀)) hσ
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [hμ i₀]
  have hsum_lt : ∑ i : Fin d,
        ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 * μ i + noiseVar)) * (Wᵀ * (K * K) * W) i i <
      ∑ i : Fin d, (t ^ 2 / (t ^ 2 * μ i + noiseVar)) * (Wᵀ * (K * K) * W) i i :=
    Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  linarith

/-- **Diagonalization at optimality**: if `K.PosDef`, `0 < noiseVar`, `ρ` is strictly Schur-concave
and continuous on `nonnegOrthant d`, and `W` is an optimal encoder (`IsOptimalEncoder K noiseVar ρ
R W`), then `Wᵀ * K * W` is diagonal. -/
theorem gram_eq_diagonal_of_isOptimalEncoder {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {noiseVar : ℝ} (hσ : 0 < noiseVar) {ρ : (Fin d → ℝ) → ℝ}
    (hρ_sc : IsStrictlySchurConcaveOn (nonnegOrthant d) ρ)
    (hρ_cont : ContinuousOn ρ (nonnegOrthant d)) {R : ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hopt : IsOptimalEncoder K noiseVar ρ R W) :
    Wᵀ * K * W = diagonal (latentVariances K W) := by
  by_contra hnot_diag
  set V := gramOrthogonal hK.posSemidef W
  set W' := W * V
  have hdec_ne : decSort (latentVariances K W) ≠ decSort (latentVariances K W') :=
    fun heq ↦ hnot_diag (gram_eq_diagonal_of_decSort_eq hK.posSemidef W heq)
  have hmaj : MajorizedBy (latentVariances K W) (latentVariances K W') :=
    majorizedBy_latentVariances_mul_gramOrthogonal hK.posSemidef W
  have hv1 : latentVariances K W ∈ nonnegOrthant d :=
    fun j ↦ latentVariances_nonneg hK.posSemidef W j
  have hv2 : latentVariances K W' ∈ nonnegOrthant d :=
    fun j ↦ latentVariances_nonneg hK.posSemidef W' j
  have hlt_R : ρ (latentVariances K W') < R :=
    (hρ_sc.2 hv1 hv2 hmaj hdec_ne).trans_le hopt.1
  have hW'_ne : W' ≠ 0 := by
    intro h0
    have hW0 : W = 0 := by
      calc W = W * (V * Vᵀ) := by rw [gramOrthogonal_mul_transpose hK.posSemidef W, Matrix.mul_one]
        _ = W' * Vᵀ := by simp only [W', Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    apply hnot_diag
    rw [hW0]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [latentVariances_def]
    · simp [hij]
  have hdiag' : W'ᵀ * K * W' = diagonal (latentVariances K W') := by
    rw [gram_mul_gramOrthogonal_eq_diagonal hK.posSemidef W,
      latentVariances_mul_gramOrthogonal hK.posSemidef W]
  let g : ℝ → (Fin d → ℝ) := fun t j ↦ t ^ 2 * latentVariances K W' j
  have hg_cont : Continuous g := continuous_pi fun j ↦ (continuous_pow 2).mul continuous_const
  have hg_mem : ∀ t : ℝ, g t ∈ nonnegOrthant d :=
    fun t j ↦ mul_nonneg (sq_nonneg t) (hv2 j)
  have hcomp_cont : Continuous (fun t ↦ ρ (g t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht_within : ContinuousWithinAt ρ (nonnegOrthant d) (g t) := hρ_cont (g t) (hg_mem t)
    have hcomp : ContinuousWithinAt (fun u ↦ ρ (g u)) Set.univ t :=
      ht_within.comp (hg_cont.continuousAt.continuousWithinAt (s := Set.univ))
        (fun u _ ↦ hg_mem u)
    simpa [continuousWithinAt_univ] using hcomp
  have hg1 : g 1 = latentVariances K W' := by ext j; simp [g]
  have htend : Tendsto (fun t : ℝ ↦ ρ (g t)) (𝓝 1) (𝓝 (ρ (latentVariances K W'))) := by
    simpa [hg1] using hcomp_cont.continuousAt.tendsto (x := (1 : ℝ))
  have hevent : ∀ᶠ t : ℝ in 𝓝 1, ρ (g t) < R := htend.eventually (gt_mem_nhds hlt_R)
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hevent
  set t : ℝ := 1 + δ / 2
  have ht1 : 1 < t := by dsimp [t]; linarith
  have hdist : dist t 1 < δ := by
    rw [Real.dist_eq, show t - 1 = δ / 2 by dsimp [t]; ring, abs_of_pos (by linarith)]
    linarith
  have hfeas_t : IsRateFeasible K ρ R (t • W') := by
    rw [isRateFeasible_def]
    have hlat : latentVariances K (t • W') = g t := by
      ext j
      simp only [latentVariances_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul, g]
      ring
    rw [hlat]
    exact (hδ_lt hdist).le
  have hmmse_lt : mmseObj K noiseVar (t • W') < mmseObj K noiseVar W := by
    have h1 := mmseObj_smul_lt_of_gram_diagonal hK hσ hW'_ne hdiag' ht1
    have h2 : mmseObj K noiseVar W' = mmseObj K noiseVar W :=
      mmseObj_mul_orthogonal hK.posSemidef hσ W V
        (gramOrthogonal_mul_transpose hK.posSemidef W)
        (gramOrthogonal_transpose_mul hK.posSemidef W)
    linarith
  linarith [hopt.2 (t • W') hfeas_t]

end StrictDiagonalization

end Papers.arxiv_2106_02796
