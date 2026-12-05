module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03535.ContinuousConvergence
public import Papers.arxiv_2107_03535.JTVAndMetrics
public import Papers.arxiv_2107_03535.SpectralBounds

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Intended-Domain Joint Witnesses and Counterexamples for Dual-Energy Tomography

Non-vacuity witnesses on the paper's actual finite-dimensional (`NIST` Table 1 dual-energy
attenuation coefficients, `α = 500`, `β = 250`) and infinite-dimensional (`L²([0, 1)²)²` with
the planar Radon operator and vanishing dyadic pixel partitions) domains, together with compiling
Lean counterexamples for every documented note in `README.md#formalization-notes`.

## Main declarations

- **NIST Table 1 finite-dimensional witness**: `Papers.arxiv_2107_03535.nistAL`,
  `Papers.arxiv_2107_03535.nistAH`, `Papers.arxiv_2107_03535.witness_nist_table1_joint`.
- **Infinite-dimensional `[0, 1)²` Radon convergence witness**:
  `Papers.arxiv_2107_03535.unitSquare`, `Papers.arxiv_2107_03535.dyadicPixel`,
  `Papers.arxiv_2107_03535.not_finiteDimensional_dualEnergySpace_unitSquare`,
  `Papers.arxiv_2107_03535.realRadonL2CLM_indicator_unitSquare_ne_zero`,
  `Papers.arxiv_2107_03535.witness_continuum_convergence_unitSquare`.
- **Formalization note counterexamples**:
  `Papers.arxiv_2107_03535.disproof_erratum1_thm_discretecont`,
  `Papers.arxiv_2107_03535.disproof_erratum2_lemmaconvex_and_pd`,
  `Papers.arxiv_2107_03535.disproof_erratum3_spectral_bounds`,
  `Papers.arxiv_2107_03535.disproof_erratum4_kroneig_real`.

## Source correspondence

- NIST Table 1 parameters (`c₁₁ = 1.491, c₁₂ = 8.561, c₂₁ = 0.456, c₂₂ = 12.32`), `α = 500`,
  `β = 250`, `γ = 1/5`, `tol = 10⁻⁸` from `main.tex` (lines
  982–995, 1203, 1240).
- Continuous `L²(Ω)²` Radon model and Theorem 2.1 (lines 294–530).
- Four formalization notes documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Matrix Kronecker InnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_03535

/-! ### 1. NIST Table 1 Finite-Dimensional Joint Witness (`AL ≠ AH` & `AL = AH`, JTV & Metrics) -/

section NISTWitness

/-- Low-energy `3 × 4` X-ray geometry matrix on a `2 × 2` pixel grid with `(Aᵀ A).trace / 4 = 1`
and `(Aᵀ A) *ᵥ e₀ = 1 • e₀`. -/
def nistAL : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | _, _ => 0

/-- Distinct high-energy `3 × 4` X-ray geometry matrix (`nistAL ≠ nistAH`) on a `2 × 2` pixel grid
with `(Aᵀ A).trace / 4 = 2` and `(Aᵀ A) *ᵥ e₀ = 2 • e₀`. -/
def nistAH : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 0 => 1
    | 2, 1 => 2
    | 2, 2 => 1
    | 2, 3 => 1
    | _, _ => 0

private lemma nistAL_ne_nistAH : nistAL ≠ nistAH := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [nistAL, nistAH] at h10

private lemma trace_nistAL : (nistALᵀ * nistAL).trace / (Fintype.card (Fin 4) : ℝ) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, Fin.sum_univ_four, Fintype.card_fin, nistAL]
  norm_num

private lemma trace_nistAH : (nistAHᵀ * nistAH).trace / (Fintype.card (Fin 4) : ℝ) = 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, Fin.sum_univ_four, Fintype.card_fin, nistAH]
  norm_num

private lemma nistAL_gram_single_zero :
    (nistALᵀ * nistAL) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      (1 : ℝ) • Pi.single (0 : Fin 4) (1 : ℝ) := by
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.swap, Fin.sum_univ_three,
      Fin.sum_univ_four, nistAL]

private lemma nistAH_gram_single_zero :
    (nistAHᵀ * nistAH) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      (2 : ℝ) • Pi.single (0 : Fin 4) (1 : ℝ) := by
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.swap, Fin.sum_univ_three,
      Fin.sum_univ_four, nistAH]; norm_num

private lemma nist_kronecker_mulVec_single_zero (T : Matrix (Fin 2) (Fin 2) ℝ)
    {A : Matrix (Fin 4) (Fin 4) ℝ} {r : ℝ}
    (hA : A *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) = r • Pi.single (0 : Fin 4) (1 : ℝ)) :
    (T ⊗ₖ A) *ᵥ stackBlocks (Pi.single (0 : Fin 4) (1 : ℝ)) 0 =
      (T ⊗ₖ (r • (1 : Matrix (Fin 4) (Fin 4) ℝ))) *ᵥ
        stackBlocks (Pi.single (0 : Fin 4) (1 : ℝ)) 0 := by
  have h1 : (r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      r • Pi.single (0 : Fin 4) (1 : ℝ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hrow (B : Matrix (Fin 4) (Fin 4) ℝ) :
      (T ⊗ₖ B) *ᵥ stackBlocks (Pi.single (0 : Fin 4) (1 : ℝ)) 0 =
        stackBlocks (fun j ↦ T 0 0 * (B *ᵥ Pi.single 0 1) j)
          (fun j ↦ T 1 0 * (B *ᵥ Pi.single 0 1) j) := by
    ext ⟨b, j⟩
    fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.single_apply, Fin.sum_univ_four]
  rw [hrow A, hrow (r • (1 : Matrix (Fin 4) (Fin 4) ℝ)), hA, h1]

private lemma nist_isGenEigenpair_one (c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH : ℝ)
    (AL AH : Matrix (Fin 3) (Fin 4) ℝ) (g s : Fin 2 × Fin 4 → ℝ)
    (hAL : (ALᵀ * AL) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      ρL • Pi.single (0 : Fin 4) (1 : ℝ))
    (hAH : (AHᵀ * AH) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      ρH • Pi.single (0 : Fin 4) (1 : ℝ)) :
    IsGenEigenpair (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s)
      (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s) (1 : ℝ)
      (stackBlocks (Pi.single (0 : Fin 4) (1 : ℝ)) 0) := by
  rw [isGenEigenpair_iff]
  refine ⟨fun h0 ↦ by simpa using congrFun h0 (0, 0), ?_⟩
  rw [one_smul, normalEqMatrix_eq_kronecker, preconditionerMatrix_eq_kronecker,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    nist_kronecker_mulVec_single_zero (coeffMatrixL c₁₁ c₁₂) hAL,
    nist_kronecker_mulVec_single_zero (coeffMatrixH c₂₁ c₂₂) hAH]

private lemma nist_quality_metrics_pos :
    let g : Fin 2 × Fin 4 → ℝ := fun _ ↦ (10 : ℝ) ^ (-11 : ℤ)
    0 < relL2Error g (fun _ ↦ 0) ∧
      0 < geomMeanError (relL2Error (firstBlock g) 0) (relL2Error (secondBlock g) 0) ∧
      whitePixelRatio 2 (thresholdSegment 0 (firstBlock g)) = 1 := by
  dsimp only
  let g : Fin 2 × Fin 4 → ℝ := fun _ ↦ (10 : ℝ) ^ (-11 : ℤ)
  have hrel1 : 0 < relL2Error g (fun _ ↦ 0) := by
    change 0 < relL2Error g 0
    rw [relL2Error_def, sub_zero]
    have hpos : 0 < ‖WithLp.toLp 2 g‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 4) ↦ z (0, 0)) h0
      simp only [PiLp.zero_apply] at h00
      dsimp [g] at h00; norm_num at h00
    rw [div_self hpos.ne']; exact zero_lt_one
  have hpos_block (u : Fin 4 → ℝ) (hu : u 0 = (10 : ℝ) ^ (-11 : ℤ)) : 0 < relL2Error u 0 := by
    rw [relL2Error_def, sub_zero]
    have hp : 0 < ‖WithLp.toLp 2 u‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 : u 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h0
      rw [hu] at h00; norm_num at h00
    rw [div_self hp.ne']; exact zero_lt_one
  have hrel2 : 0 < geomMeanError (relL2Error (firstBlock g) 0) (relL2Error (secondBlock g) 0) := by
    rw [geomMeanError_def]
    exact Real.sqrt_pos.mpr (mul_pos (hpos_block _ rfl) (hpos_block _ rfl))
  have hwhite : whitePixelRatio 2 (thresholdSegment 0 (firstBlock g)) = 1 := by
    rw [whitePixelRatio_def, nnzCount_thresholdSegment]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ (0 : ℝ) < firstBlock g i) = Finset.univ := by
      refine Finset.filter_eq_self.mpr fun i _ ↦ ?_
      rw [firstBlock_apply]; dsimp [g]; norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ⟨hrel1, hrel2, hwhite⟩

private lemma regKernelK_mulVec_const (α β c : ℝ) (g : Fin 2 × Fin 4 → ℝ)
    (hg : ∀ p, g p = c) :
    (regKernelK α β ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ g = ((α + β) * c) • fun _ ↦ 1 := by
  ext ⟨a, i⟩
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      hg] <;> ring

/-- Joint non-vacuity witness on the real NIST Table 1 dual-energy parameters
`(c₁₁, c₁₂, c₂₁, c₂₂) = (1.491, 8.561, 0.456, 12.32)`, `α = 500`, `β = 250`, `γ = 1/5`,
`tol = 10⁻⁸` on a `2 × 2` pixel grid, simultaneously satisfying the discrete IPM central-path,
neighborhood, stopping-criterion, Schur-solver, QP/variational unique-minimizer, JTV, metric,
and both identical (`AL = AH`) and non-identical (`AL ≠ AH`) spectral bound theorems. -/
theorem witness_nist_table1_joint :
    let c₁₁ : ℝ := 1.491
    let c₁₂ : ℝ := 8.561
    let c₂₁ : ℝ := 0.456
    let c₂₂ : ℝ := 12.32
    let α : ℝ := 500
    let β : ℝ := 250
    let g : Fin 2 × Fin 4 → ℝ := fun _ ↦ (10 : ℝ) ^ (-11 : ℤ)
    let s : Fin 2 × Fin 4 → ℝ := fun _ ↦ 750 * (10 : ℝ) ^ (-11 : ℤ)
    let μ : ℝ := 750 * (10 : ℝ) ^ (-22 : ℤ)
    let ρL : ℝ := (nistALᵀ * nistAL).trace / (Fintype.card (Fin 4) : ℝ)
    let ρH : ℝ := (nistAHᵀ * nistAH).trace / (Fintype.card (Fin 4) : ℝ)
    let 𝒜 := attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH
    let Q := qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH α β
    let m := 𝒜 *ᵥ g
    let Atm := 𝒜ᵀ *ᵥ m
    let M := normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH α β g s
    let P := preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s
    let Mid := normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAL α β g s
    let Pid := preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρL g s
    let v : Fin 2 × Fin 4 → ℝ := stackBlocks (Pi.single 0 1) 0
    let hF := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂
    let hFL := isSymm_coeffMatrixL c₁₁ c₁₂
    let hFH := isSymm_coeffMatrixH c₂₁ c₂₂
    let hMρ := isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH
    nistAL ≠ nistAH ∧
      IsCentralPathPoint Q Atm μ g s ∧
      (g, s) ∈ ipmNeighborhood (1 / 5 : ℝ) μ ∧
      ipmStopCriterion Q Atm g s μ ((10 : ℝ) ^ (-8 : ℤ)) ∧
      M.PosDef ∧ P.PosDef ∧
      (∀ y₁ y₂ : Fin 4 → ℝ, ∃ x₁ x₂ : Fin 4 → ℝ,
        P *ᵥ stackBlocks x₁ x₂ = stackBlocks y₁ y₂) ∧
      (∃! gStar, gStar ∈ nonnegCone (Fin 2 × Fin 4) ∧
        IsMinOn (ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH m α β)
          (nonnegCone (Fin 2 × Fin 4)) gStar) ∧
      IsGenEigenpair Mid Pid (1 : ℝ) v ∧
      (1 : ℝ) ∈ spectrum ℝ (Pid⁻¹ * Mid) ∧
      (1 : ℝ) ∈ Set.Icc ((α - β) / (ρL * hF.maxEigenvalue + α + β))
        ((‖nistAL‖ ^ 2 * hF.maxEigenvalue + α + β) / (ρL * hF.minEigenvalue + α - β)) ∧
      IsGenEigenpair M P (1 : ℝ) v ∧
      (1 : ℝ) ∈ spectrum ℝ (P⁻¹ * M) ∧
      (1 : ℝ) ∈ Set.Icc ((α - β) / (hMρ.maxEigenvalue + α + β))
        ((‖nistAL‖ ^ 2 * hFL.maxEigenvalue + ‖nistAH‖ ^ 2 * hFH.maxEigenvalue + α + β) /
          (hMρ.minEigenvalue + α - β)) ∧
      (∃ gJtv ∈ {h : Fin 2 × Fin (2 * 2) → ℝ | ∀ i, 0 ≤ h i},
        IsMinOn (jtvVariationalFunctional 2 𝒜 m 1)
          {h : Fin 2 × Fin (2 * 2) → ℝ | ∀ i, 0 ≤ h i} gJtv) ∧
      0 < relL2Error g (fun _ ↦ 0) ∧
      0 < geomMeanError (relL2Error (firstBlock g) 0) (relL2Error (secondBlock g) 0) ∧
      whitePixelRatio 2 (thresholdSegment 0 (firstBlock g)) = 1 := by
  dsimp only
  set c₁₁ : ℝ := 1.491; set c₁₂ : ℝ := 8.561; set c₂₁ : ℝ := 0.456; set c₂₂ : ℝ := 12.32
  set α : ℝ := 500; set β : ℝ := 250
  set g : Fin 2 × Fin 4 → ℝ := fun _ ↦ (10 : ℝ) ^ (-11 : ℤ)
  set s : Fin 2 × Fin 4 → ℝ := fun _ ↦ 750 * (10 : ℝ) ^ (-11 : ℤ)
  set μ : ℝ := 750 * (10 : ℝ) ^ (-22 : ℤ)
  set ρL : ℝ := (nistALᵀ * nistAL).trace / (Fintype.card (Fin 4) : ℝ)
  set ρH : ℝ := (nistAHᵀ * nistAH).trace / (Fintype.card (Fin 4) : ℝ)
  set 𝒜 := attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH
  set Q := qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH α β
  set m := 𝒜 *ᵥ g
  set Atm := 𝒜ᵀ *ᵥ m
  set M := normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH α β g s
  set P := preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s
  set Mid := normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAL α β g s
  set Pid := preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρL g s
  have hg_pos : ∀ p, 0 < g p := fun _ ↦ by dsimp [g]; positivity
  have hs_pos : ∀ p, 0 < s p := fun _ ↦ by dsimp [s]; positivity
  have hQ2g : qpMatrixQ2 (Fin 4) α β *ᵥ g = s := by
    rw [qpMatrixQ2_eq_kronecker, regKernelK_mulVec_const α β ((10 : ℝ) ^ (-11 : ℤ)) g (fun _ ↦ rfl)]
    ext p; dsimp [α, β, s]; ring
  have hQg_sub : Q *ᵥ g - s = Atm := by
    have hQ1 : qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH *ᵥ g = Atm := by
      dsimp [Atm, m]
      rw [qpMatrixQ1_eq_transpose_mul, Matrix.mulVec_mulVec]
    dsimp [Q]; rw [qpMatrixQ_def, Matrix.add_mulVec, hQ1, hQ2g, add_sub_cancel_right]
  have hcomp : (Matrix.diagonal g * Matrix.diagonal s) *ᵥ onesVec (Fin 2 × Fin 4) =
      μ • onesVec (Fin 2 × Fin 4) := by
    ext p
    rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    simp only [onesVec_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    dsimp [g, s, μ]; ring
  have hcp : IsCentralPathPoint Q Atm μ g s := ⟨hg_pos, hs_pos, hQg_sub, hcomp⟩
  have hnbhd : (g, s) ∈ ipmNeighborhood (1 / 5 : ℝ) μ := by
    refine ⟨hg_pos, hs_pos, fun p ↦ ?_⟩
    have hgs : g p * s p = μ := by dsimp [g, s, μ]; ring
    rw [hgs]; constructor
    · exact mul_le_of_le_one_left (by dsimp [μ]; positivity) (by norm_num)
    · rw [le_div_iff₀ (by norm_num)]; exact mul_le_of_le_one_right (by dsimp [μ]; positivity)
        (by norm_num)
  have hm_ne : m ≠ 0 := by
    intro h0
    have h00 := congrFun h0 (0, 0)
    simp only [m, 𝒜, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, Fin.isValue, attenuationMatrix_apply_zero_zero,
      attenuationMatrix_apply_zero_one, nistAL, Pi.zero_apply] at h00
    dsimp [g, c₁₁, c₁₂] at h00
    norm_num at h00
  have hAtm_ne : Atm ≠ 0 := by
    intro h0
    have hdot : g ⬝ᵥ Atm = m ⬝ᵥ m := by
      dsimp [Atm]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h0, dotProduct_zero] at hdot
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hm_ne
    have hpos : 0 < m ⬝ᵥ m := Finset.sum_pos' (fun q _ ↦ mul_self_nonneg (m q))
      ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
    linarith
  have hstop : ipmStopCriterion Q Atm g s μ ((10 : ℝ) ^ (-8 : ℤ)) :=
    ipmStopCriterion_of_isCentralPathPoint hcp hAtm_ne (by norm_num) (by dsimp [μ]; norm_num)
  have hαβ_le : -α ≤ β ∧ β ≤ α := by dsimp [α, β]; norm_num
  have hαβ_lt : -α < β ∧ β < α := by dsimp [α, β]; norm_num
  have hρL0 : 0 ≤ ρL := trace_transpose_mul_div_card_nonneg nistAL
  have hρH0 : 0 ≤ ρH := trace_transpose_mul_div_card_nonneg nistAH
  have hρL_hi : ρL ≤ ‖nistAL‖ ^ 2 := trace_transpose_mul_div_card_le_opNorm_sq nistAL
  have hρH_hi : ρH ≤ ‖nistAH‖ ^ 2 := trace_transpose_mul_div_card_le_opNorm_sq nistAH
  have hM_pd : M.PosDef := posDef_normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH hαβ_le hg_pos hs_pos
  have hP_pd : P.PosDef :=
    posDef_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ hαβ_le hρL0 hρH0 hg_pos hs_pos
  have hschur : ∀ y₁ y₂ : Fin 4 → ℝ, ∃ x₁ x₂ : Fin 4 → ℝ,
      P *ᵥ stackBlocks x₁ x₂ = stackBlocks y₁ y₂ := fun y₁ y₂ ↦ by
    let d11 : Fin 4 → ℝ := fun i ↦ c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH + α + s (0, i) / g (0, i)
    let d12 : Fin 4 → ℝ := fun _ ↦ c₁₁ * c₁₂ * ρL + c₂₁ * c₂₂ * ρH + β
    let d22 : Fin 4 → ℝ := fun i ↦ c₁₂ ^ 2 * ρL + c₂₂ ^ 2 * ρH + α + s (1, i) / g (1, i)
    refine ⟨fun i ↦ (y₁ i - d12 i *
        ((y₂ i - (d12 i / d11 i) * y₁ i) / (d22 i - d12 i ^ 2 / d11 i))) / d11 i,
      fun i ↦ (y₂ i - (d12 i / d11 i) * y₁ i) / (d22 i - d12 i ^ 2 / d11 i), ?_⟩
    exact (preconditionerMatrix_mulVec_iff_schur_solve c₁₁ c₁₂ c₂₁ c₂₂ hαβ_le hρL0 hρH0
      hg_pos hs_pos _ _ y₁ y₂).mpr fun _ ↦ ⟨rfl, rfl⟩
  have hAL_eig : (nistALᵀ * nistAL) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      ρL • Pi.single (0 : Fin 4) (1 : ℝ) := by
    rw [show ρL = 1 from trace_nistAL]; exact nistAL_gram_single_zero
  have hAH_eig : (nistAHᵀ * nistAH) *ᵥ Pi.single (0 : Fin 4) (1 : ℝ) =
      ρH • Pi.single (0 : Fin 4) (1 : ℝ) := by
    rw [show ρH = 2 from trace_nistAH]; exact nistAH_gram_single_zero
  have heig_id : IsGenEigenpair Mid Pid (1 : ℝ) (stackBlocks (Pi.single 0 1) 0) :=
    nist_isGenEigenpair_one c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρL nistAL nistAL g s hAL_eig hAL_eig
  have heig_nonid : IsGenEigenpair M P (1 : ℝ) (stackBlocks (Pi.single 0 1) 0) :=
    nist_isGenEigenpair_one c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH nistAL nistAH g s hAL_eig hAH_eig
  have hspec_id : (1 : ℝ) ∈ spectrum ℝ (Pid⁻¹ * Mid) :=
    (isGenEigenpair_iff_mem_spectrum
      (isUnit_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ hαβ_le hρL0 hρL0 hg_pos hs_pos) 1).mp
      ⟨_, heig_id⟩
  have hspec_nonid : (1 : ℝ) ∈ spectrum ℝ (P⁻¹ * M) :=
    (isGenEigenpair_iff_mem_spectrum
      (isUnit_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ hαβ_le hρL0 hρH0 hg_pos hs_pos) 1).mp
      ⟨_, heig_nonid⟩
  have hden_id : 0 < ρL * (isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).minEigenvalue + α - β := by
    have h1 := mul_nonneg hρL0 (minEigenvalue_coeffMatrixF_nonneg c₁₁ c₁₂ c₂₁ c₂₂)
    dsimp [α, β]; linarith
  have hden_nonid : 0 < (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).minEigenvalue + α - β := by
    have h1 := minEigenvalue_mixedCoeffMatrix_nonneg c₁₁ c₁₂ c₂₁ c₂₂ hρL0 hρH0
    dsimp [α, β]; linarith
  have hbound_id := lemma_bound_spectrum c₁₁ c₁₂ c₂₁ c₂₂ nistAL (by dsimp [β]; norm_num)
    (by dsimp [α, β]; norm_num) hρL0 hρL_hi hden_id hg_pos hs_pos hspec_id
  have hbound_nonid := spectralBound_nonidentical_spectrum c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH
    (by dsimp [β]; norm_num) (by dsimp [α, β]; norm_num) hρL0 hρL_hi hρH0 hρH_hi hden_nonid
    hg_pos hs_pos hspec_nonid
  have ⟨hrel1, hrel2, hwhite⟩ := nist_quality_metrics_pos
  exact ⟨nistAL_ne_nistAH, hcp, hnbhd, hstop, hM_pd, hP_pd, hschur,
    existsUnique_isMinOn_ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ nistAL nistAH m hαβ_lt,
    heig_id, hspec_id, hbound_id, heig_nonid, hspec_nonid, hbound_nonid,
    exists_isMinOn_jtvVariationalFunctional 2 𝒜 m zero_lt_one, hrel1, hrel2, hwhite⟩

end NISTWitness

/-! ### 2. Infinite-Dimensional `[0, 1)²` Continuum Radon Witness -/

section ContinuumWitness

/-- Canonical planar unit square `Ω = [0, 1) × [0, 1)` in `ℝ²`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ico 0 1 ∧ x 1 ∈ Set.Ico 0 1}

/-- Dyadic sub-square pixel partition `U_N(j₁, j₂)` of side length `1 / (N + 1)` on `[0, 1)²`. -/
def dyadicPixel (N : ℕ) (j : Fin (N + 1) × Fin (N + 1)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ico ((j.1 : ℝ) / (N + 1 : ℝ)) (((j.1 : ℝ) + 1) / (N + 1 : ℝ)) ∧
       x 1 ∈ Set.Ico ((j.2 : ℝ) / (N + 1 : ℝ)) (((j.2 : ℝ) + 1) / (N + 1 : ℝ))}

private lemma measurableSet_box (a₀ b₀ a₁ b₁ : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ico a₀ b₀ ∧ x 1 ∈ Set.Ico a₁ b₁} :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Ico).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurableSet_Ico)

private lemma volume_box (a₀ b₀ a₁ b₁ : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ico a₀ b₀ ∧ x 1 ∈ Set.Ico a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Ico a₀ b₀ ∧ x 1 ∈ Set.Ico a₁ b₁}
  let a : Fin 2 → ℝ := fun | 0 => a₀ | 1 => a₁
  let b : Fin 2 → ℝ := fun | 0 => b₀ | 1 => b₁
  have hs_meas : MeasurableSet s := measurableSet_box a₀ b₀ a₁ b₁
  have hpre : (WithLp.toLp 2 ⁻¹' s) = Set.pi Set.univ fun i : Fin 2 ↦ Set.Ico (a i) (b i) := by
    ext x; simp [s, a, b, Fin.forall_fin_two]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hs_meas.nullMeasurableSet,
    hpre, Real.volume_pi_Ico, Fin.prod_univ_two]

/-- The unit square `unitSquare` is Lebesgue measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare := measurableSet_box 0 1 0 1

/-- The Lebesgue measure of `unitSquare` equals `1`. -/
theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, volume_box]
  norm_num

private lemma smul_mem_nonnegL2PairCone {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (ht : 0 ≤ t) {g : DualEnergySpace Ω} (hg : g ∈ nonnegL2PairCone Ω) :
    t • g ∈ nonnegL2PairCone Ω := by
  refine ⟨?_, ?_⟩ <;> rw [mem_nonnegL2Cone_iff]
  · filter_upwards [Lp.coeFn_smul t (g 0), mem_nonnegL2Cone_iff.mp hg.1] with x hx1 hx2
    change 0 ≤ (t • g 0) x
    rw [hx1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ht hx2
  · filter_upwards [Lp.coeFn_smul t (g 1), mem_nonnegL2Cone_iff.mp hg.2] with x hx1 hx2
    change 0 ≤ (t • g 1) x
    rw [hx1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ht hx2

private lemma indicatorConstLp_one_unitSquare_mem_nonnegL2Cone
    (hΩ_ne : volume.restrict unitSquare unitSquare ≠ ⊤) :
    indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ) ∈ nonnegL2Cone unitSquare := by
  rw [mem_nonnegL2Cone_iff]
  have hae : (indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitSquare]
      unitSquare.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hae] with x hx
  rw [Pi.zero_apply, hx]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

private lemma norm_sq_indicatorConstLp_one_unitSquare
    (hΩ_ne : volume.restrict unitSquare unitSquare ≠ ⊤) :
    ‖indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ)‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_unitSquare
      measurableSet_unitSquare (hμs := hΩ_ne) (hμt := hΩ_ne),
    Set.inter_self, Measure.real_def, Measure.restrict_apply measurableSet_unitSquare,
    Set.inter_self, volume_unitSquare, ENNReal.toReal_one]

/-- The unit square `unitSquare` is contained in the closed ball of radius `2`. -/
theorem unitSquare_subset_closedBall :
    unitSquare ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  exact le_of_sq_le_sq hsq (by norm_num)

/-- Each dyadic sub-square `dyadicPixel N j` is Lebesgue measurable. -/
theorem measurableSet_dyadicPixel (N : ℕ) (j : Fin (N + 1) × Fin (N + 1)) :
    MeasurableSet (dyadicPixel N j) :=
  measurableSet_box _ _ _ _

private lemma fin_eq_of_mem_dyadicIco {N : ℕ} {a b : Fin (N + 1)} {t : ℝ}
    (ha : t ∈ Set.Ico ((a : ℝ) / (N + 1 : ℝ)) (((a : ℝ) + 1) / (N + 1 : ℝ)))
    (hb : t ∈ Set.Ico ((b : ℝ) / (N + 1 : ℝ)) (((b : ℝ) + 1) / (N + 1 : ℝ))) : a = b := by
  by_contra hne
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hstep : (a.val + 1 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((a : ℝ) + 1) / (N + 1 : ℝ) ≤ (b : ℝ) / (N + 1 : ℝ) :=
      div_le_div_of_nonneg_right hstep hpos.le
    linarith [ha.2, hb.1]
  · have hstep : (b.val + 1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((b : ℝ) + 1) / (N + 1 : ℝ) ≤ (a : ℝ) / (N + 1 : ℝ) :=
      div_le_div_of_nonneg_right hstep hpos.le
    linarith [hb.2, ha.1]

/-- Distinct dyadic pixels in level `N` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicPixel (N : ℕ) : Pairwise (Disjoint on (dyadicPixel N)) := by
  intro j k hjk
  change Disjoint (dyadicPixel N j) (dyadicPixel N k)
  rw [Set.disjoint_left]
  intro x hxj hxk
  apply hjk
  exact Prod.ext (fin_eq_of_mem_dyadicIco hxj.1 hxk.1) (fin_eq_of_mem_dyadicIco hxj.2 hxk.2)

/-- The union of all level-`N` dyadic pixels equals `unitSquare`. -/
theorem iUnion_dyadicPixel (N : ℕ) : (⋃ j, dyadicPixel N j) = unitSquare := by
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hx⟩
    have hj0_le : (j.1.val + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.1.isLt
    have hj1_le : (j.2.val + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2.isLt
    refine ⟨⟨le_trans (by positivity) hx.1.1, lt_of_lt_of_le hx.1.2 ?_⟩,
      ⟨le_trans (by positivity) hx.2.1, lt_of_lt_of_le hx.2.2 ?_⟩⟩
    · exact (div_le_one hpos).mpr hj0_le
    · exact (div_le_one hpos).mpr hj1_le
  · rintro ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
    have hlt0 : x 0 * (N + 1 : ℝ) < (N + 1 : ℝ) := by nlinarith
    have hlt1 : x 1 * (N + 1 : ℝ) < (N + 1 : ℝ) := by nlinarith
    have hk0 : Nat.floor (x 0 * (N + 1 : ℝ)) < N + 1 :=
      Nat.floor_lt (mul_nonneg hx0_lo hpos.le) |>.mpr (by exact_mod_cast hlt0)
    have hk1 : Nat.floor (x 1 * (N + 1 : ℝ)) < N + 1 :=
      Nat.floor_lt (mul_nonneg hx1_lo hpos.le) |>.mpr (by exact_mod_cast hlt1)
    refine ⟨(⟨Nat.floor (x 0 * (N + 1 : ℝ)), hk0⟩,
      ⟨Nat.floor (x 1 * (N + 1 : ℝ)), hk1⟩), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · rw [div_le_iff₀ hpos]
      exact Nat.floor_le (mul_nonneg hx0_lo hpos.le)
    · rw [lt_div_iff₀ hpos]
      exact Nat.lt_floor_add_one (x 0 * (N + 1 : ℝ))
    · rw [div_le_iff₀ hpos]
      exact Nat.floor_le (mul_nonneg hx1_lo hpos.le)
    · rw [lt_div_iff₀ hpos]
      exact Nat.lt_floor_add_one (x 1 * (N + 1 : ℝ))

/-- Every dyadic pixel has strictly positive Lebesgue measure. -/
theorem volume_dyadicPixel_pos (N : ℕ) (j : Fin (N + 1) × Fin (N + 1)) :
    0 < volume (dyadicPixel N j) := by
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  rw [dyadicPixel, volume_box]
  have hsub (a : ℝ) : ((a + 1) / (N + 1 : ℝ) - a / (N + 1 : ℝ)) = 1 / (N + 1 : ℝ) := by ring
  rw [hsub, hsub]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Every dyadic pixel has finite Lebesgue measure. -/
theorem volume_dyadicPixel_lt_top (N : ℕ) (j : Fin (N + 1) × Fin (N + 1)) :
    volume (dyadicPixel N j) < ⊤ := by
  rw [dyadicPixel, volume_box]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Diameters of level-`N` dyadic pixels vanish uniformly as `N → ∞`. -/
theorem dyadicPixel_diam_bound :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ dyadicPixel N j, ∀ y ∈ dyadicPixel N j, dist x y ≤ δ N := by
  refine ⟨fun N ↦ (2 : ℝ) / (N + 1 : ℝ), ?_, fun N j x hx y hy ↦ ?_⟩
  · simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      |>.const_div_atTop 2
  · rw [dist_eq_norm]
    have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have h0 : |x 0 - y 0| ≤ 1 / (N + 1 : ℝ) := by
      have hsub : ((j.1 : ℝ) + 1) / (N + 1 : ℝ) - (j.1 : ℝ) / (N + 1 : ℝ) = 1 / (N + 1 : ℝ) := by
        ring
      exact abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2, hsub], by linarith [hy.1.1, hx.1.2, hsub]⟩
    have h1 : |x 1 - y 1| ≤ 1 / (N + 1 : ℝ) := by
      have hsub : ((j.2 : ℝ) + 1) / (N + 1 : ℝ) - (j.2 : ℝ) / (N + 1 : ℝ) = 1 / (N + 1 : ℝ) := by
        ring
      exact abs_le.mpr ⟨by linarith [hx.2.1, hy.2.2, hsub], by linarith [hy.2.1, hx.2.2, hsub]⟩
    have hsq : ‖x - y‖ ^ 2 ≤ ((2 : ℝ) / (N + 1 : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hs0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hs0 hs1
      have h4 : ((2 : ℝ) / (N + 1 : ℝ)) ^ 2 = 4 * (1 / (N + 1 : ℝ)) ^ 2 := by ring
      linarith [hs0, hs1, sq_nonneg (1 / (N + 1 : ℝ)), h4]
    exact le_of_sq_le_sq hsq (by positivity)

/-- `DualEnergySpace unitSquare` is genuinely infinite-dimensional. -/
theorem not_finiteDimensional_dualEnergySpace_unitSquare :
    ¬ FiniteDimensional ℝ (DualEnergySpace unitSquare) := by
  intro hfd
  let n : ℕ := Module.finrank ℝ (DualEnergySpace unitSquare)
  let φ : Fin (n + 1) × Fin (n + 1) → L2Omega unitSquare :=
    pixelBasisFun unitSquare dyadicPixel measurableSet_dyadicPixel volume_dyadicPixel_lt_top n
  let ψ : Fin (n + 1) × Fin (n + 1) → DualEnergySpace unitSquare :=
    fun j ↦ WithLp.toLp 2 (Fin.cases (φ j) (fun _ ↦ 0))
  have horth : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]
    intro j k
    have hψ0 (i) : ψ i 0 = φ i := rfl
    have hψ1 (i) : ψ i 1 = 0 := rfl
    rw [inner_dualEnergySpace, hψ0, hψ0, hψ1, hψ1, inner_zero_right, add_zero]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq,
        norm_pixelBasisFun_eq_one unitSquare dyadicPixel measurableSet_dyadicPixel
          iUnion_dyadicPixel volume_dyadicPixel_pos volume_dyadicPixel_lt_top n j, one_pow]
    · rw [ite_eq_right hjk]
      exact inner_pixelBasisFun_eq_zero unitSquare dyadicPixel measurableSet_dyadicPixel
        pairwise_disjoint_dyadicPixel volume_dyadicPixel_lt_top n hjk
  have hle : Fintype.card (Fin (n + 1) × Fin (n + 1)) ≤ n :=
    horth.linearIndependent.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  nlinarith

/-- Non-degeneracy of the planar Radon L² operator on the unit-square indicator `1_{[0, 1)²}`. -/
theorem realRadonL2CLM_indicator_unitSquare_ne_zero :
    realRadonL2CLM unitSquare measurableSet_unitSquare zero_lt_two unitSquare_subset_closedBall
      (indicatorConstLp 2 measurableSet_unitSquare
        ((Measure.restrict_apply_le unitSquare unitSquare).trans_lt
          (volume_unitSquare ▸ ENNReal.one_lt_top)).ne (1 : ℝ)) ≠ 0 := by
  have hΩ_ne : volume.restrict unitSquare unitSquare ≠ ⊤ :=
    ((Measure.restrict_apply_le unitSquare unitSquare).trans_lt
      (volume_unitSquare ▸ ENNReal.one_lt_top)).ne
  let f₁ : L2Omega unitSquare := indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ)
  intro h0
  let F0 : EuclideanSpace ℝ (Fin 2) → ℝ := unitSquare.indicator (fun _ ↦ (1 : ℝ))
  have hcoe_f₁ : unitSquare.indicator (f₁ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] F0 := by
    have hae := (ae_restrict_iff' measurableSet_unitSquare).mp
      (indicatorConstLp_coeFn : (f₁ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitSquare]
        unitSquare.indicator (fun _ ↦ (1 : ℝ)))
    filter_upwards [hae] with x hx
    by_cases hxΩ : x ∈ unitSquare
    · rw [Set.indicator_of_mem hxΩ]
      exact hx hxΩ
    · simp only [F0, Set.indicator_of_notMem hxΩ]
  have hae_R := ae_realRadonTransform_congr hcoe_f₁
  have hcoe_clm := realRadonL2CLM_coeFn_ae unitSquare measurableSet_unitSquare zero_lt_two
    unitSquare_subset_closedBall f₁
  have hae_zero :
      (realRadonL2CLM unitSquare measurableSet_unitSquare zero_lt_two
        unitSquare_subset_closedBall f₁ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[radonMeasure2] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℝ 2 radonMeasure2
  have hae_F0 : ∀ᵐ p ∂radonMeasure2, realRadonTransform F0 p.1 p.2 = 0 := by
    filter_upwards [hae_R, hcoe_clm, hae_zero] with p hp1 hp2 hp3
    change Function.uncurry (realRadonTransform F0) p = 0
    rw [← hp1, ← hp2]
    exact hp3
  rw [radonMeasure2_def] at hae_F0
  have hae_ae := Measure.ae_ae_of_ae_prod hae_F0
  have hex_ω : ∃ ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ᵐ s : ℝ, realRadonTransform F0 ω₀ s = 0 := by
    by_contra hnone
    have hzero : Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = 0 :=
      measure_mono_null (t := {ω | ¬ ∀ᵐ s : ℝ, realRadonTransform F0 ω s = 0})
        (fun ω _ h ↦ hnone ⟨ω, h⟩) (ae_iff.mp hae_ae)
    rw [toSphere_volume_two_univ] at hzero
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' hzero
  obtain ⟨ω₀, hω₀⟩ := hex_ω
  have hint_zero : ∫ s : ℝ, realRadonTransform F0 ω₀ s = 0 := integral_eq_zero_of_ae hω₀
  have hF0_int_real : Integrable F0 volume :=
    (integrableOn_const (C := (1 : ℝ))
      (hs := (volume_unitSquare ▸ ENNReal.one_lt_top).ne)).integrable_indicator
      measurableSet_unitSquare
  have hF0_int : Integrable (fun x ↦ (F0 x : ℂ)) volume := hF0_int_real.ofReal
  have hslice_int : Integrable (radonTransform (fun x ↦ (F0 x : ℂ)) ω₀.1) volume :=
    integrable_radonTransform ω₀.1 (by simp) hF0_int
  have h_re_int : ∫ s : ℝ, realRadonTransform F0 ω₀ s =
      (∫ s : ℝ, radonTransform (fun x ↦ (F0 x : ℂ)) ω₀.1 s).re := by
    simp_rw [realRadonTransform_eq_re_radonTransform]
    simpa only [RCLike.re_to_complex] using integral_re hslice_int
  have hint_one : ∫ s : ℝ, realRadonTransform F0 ω₀ s = 1 := by
    rw [h_re_int, integral_radonTransform ω₀.1 (by simp) hF0_int]
    have hC : ∫ x, (F0 x : ℂ) = ((∫ x, F0 x : ℝ) : ℂ) := integral_ofReal
    rw [hC, Complex.ofReal_re]
    change ∫ x, unitSquare.indicator (fun _ ↦ (1 : ℝ)) x = 1
    rw [integral_indicator measurableSet_unitSquare, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, volume_unitSquare, ENNReal.toReal_one]
  linarith

/-- Joint non-vacuity witness for Theorem 2.1 (`discreteCont_tendsto_minimizers`)
on the infinite-dimensional Hilbert space `DualEnergySpace unitSquare` with the NIST dual-energy
Radon operator (`α = 500, β = 250`), nonzero data `m ≠ 0`, and dyadic pixel partitions,
producing a genuinely nonzero continuum minimizer `g* ≠ 0` and strongly convergent sequence
`‖g*_N - g*‖ → 0`. -/
theorem witness_continuum_convergence_unitSquare :
    let Ω := unitSquare
    let A := dualEnergyRadonCLM Ω measurableSet_unitSquare zero_lt_two
      unitSquare_subset_closedBall 1.491 8.561 0.456 12.32
    let hΩ_ne : volume.restrict Ω Ω ≠ ⊤ :=
      ((Measure.restrict_apply_le Ω Ω).trans_lt (volume_unitSquare ▸ ENNReal.one_lt_top)).ne
    let f₁ : L2Omega Ω := indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ)
    let gTrue : DualEnergySpace Ω := WithLp.toLp 2 (Fin.cases f₁ (fun _ ↦ 0))
    let m : PiLp 2 (fun _ : Fin 2 ↦ MeasureTheory.Lp ℝ 2 MeasureTheory.radonMeasure2) := A gTrue
    ¬ FiniteDimensional ℝ (DualEnergySpace Ω) ∧
      m ≠ 0 ∧
      ∃ (gStar : DualEnergySpace Ω) (gStarN : ℕ → DualEnergySpace Ω),
        gStar ≠ 0 ∧
        IsMinOn (contObjF A m 500 250) Set.univ gStar ∧
        (∀ N, IsMinOn (approxObjF A (dualPixelProj Ω dyadicPixel measurableSet_dyadicPixel
          volume_dyadicPixel_lt_top N) m 500 250) Set.univ (gStarN N)) ∧
        Tendsto (fun N ↦ ‖gStarN N - gStar‖) atTop (𝓝 0) ∧
        Tendsto gStarN atTop (𝓝 gStar) := by
  dsimp only
  set Ω := unitSquare
  set A := dualEnergyRadonCLM Ω measurableSet_unitSquare zero_lt_two
    unitSquare_subset_closedBall 1.491 8.561 0.456 12.32
  have hΩ_ne : volume.restrict Ω Ω ≠ ⊤ :=
    ((Measure.restrict_apply_le Ω Ω).trans_lt (volume_unitSquare ▸ ENNReal.one_lt_top)).ne
  let f₁ : L2Omega Ω := indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ)
  let gTrue : DualEnergySpace Ω := WithLp.toLp 2 (Fin.cases f₁ (fun _ ↦ 0))
  let m := A gTrue
  have hRf1_ne := realRadonL2CLM_indicator_unitSquare_ne_zero
  have hm_ne : m ≠ 0 := by
    intro h0
    have hm0 := congrArg (fun z : PiLp 2 (fun _ : Fin 2 ↦ MeasureTheory.Lp ℝ 2 radonMeasure2) ↦
      z 0) h0
    have hev : m 0 = (1.491 : ℝ) • realRadonL2CLM Ω measurableSet_unitSquare zero_lt_two
        unitSquare_subset_closedBall f₁ := by
      have hgT0 : gTrue 0 = f₁ := rfl
      have hgT1 : gTrue 1 = 0 := rfl
      simp only [m, A, dualEnergyRadonCLM_zero, hgT0, hgT1, map_zero, smul_zero, add_zero]
    rw [hev, PiLp.zero_apply] at hm0
    exact hRf1_ne ((smul_eq_zero.mp hm0).resolve_left (by norm_num))
  have hf1_norm_sq : ‖f₁‖ ^ 2 = 1 := norm_sq_indicatorConstLp_one_unitSquare hΩ_ne
  have hgTrue_ne : gTrue ≠ 0 := by
    intro h0
    have h00 : f₁ = 0 := congrArg (fun z : DualEnergySpace Ω ↦ z 0) h0
    rw [h00, norm_zero, zero_pow two_ne_zero] at hf1_norm_sq
    norm_num at hf1_norm_sq
  have hQ_pos : 0 < contQuadFormQ A 500 250 gTrue := by
    have hge := contQuadFormQ_ge A 500 250 gTrue
    have hnorm_pos : 0 < ‖gTrue‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgTrue_ne)
    nlinarith [show (500 : ℝ) - |250| / 2 = 375 by norm_num]
  obtain ⟨gStar, hgStar_min, -⟩ :=
    existsUnique_isMinOn_contObjF A m (α := 500) (β := 250) (by norm_num) (by norm_num)
  have hgStarN_ex (N : ℕ) : ∃ gN : DualEnergySpace Ω,
      IsMinOn (approxObjF A (dualPixelProj Ω dyadicPixel measurableSet_dyadicPixel
        volume_dyadicPixel_lt_top N) m 500 250) Set.univ gN := by
    obtain ⟨gN, hgN, -⟩ := existsUnique_isMinOn_approxObjF A
      (norm_dualPixelProj_le_norm Ω dyadicPixel measurableSet_dyadicPixel
        volume_dyadicPixel_lt_top N) m (α := 500) (β := 250) (by norm_num) (by norm_num)
    exact ⟨gN, hgN⟩
  let gStarN : ℕ → DualEnergySpace Ω := fun N ↦ Classical.choose (hgStarN_ex N)
  have hgStarN_min : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω dyadicPixel
      measurableSet_dyadicPixel volume_dyadicPixel_lt_top N) m 500 250) Set.univ (gStarN N) :=
    fun N ↦ Classical.choose_spec (hgStarN_ex N)
  have hgStar_ne : gStar ≠ 0 := by
    intro h0
    let t₀ : ℝ := ‖m‖ ^ 2 / contQuadFormQ A 500 250 gTrue
    have ht0_pos : 0 < t₀ := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hm_ne)) hQ_pos
    let gt : DualEnergySpace Ω := t₀ • gTrue
    have hf1_cone : f₁ ∈ nonnegL2Cone Ω := indicatorConstLp_one_unitSquare_mem_nonnegL2Cone hΩ_ne
    have hgTrue_cone : gTrue ∈ nonnegL2PairCone Ω := by
      refine ⟨hf1_cone, ?_⟩
      rw [mem_nonnegL2Cone_iff]
      have hgT1 : gTrue 1 = 0 := rfl
      rw [hgT1]
      exact ((Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm).le
    have hgt_cone : gt ∈ nonnegL2PairCone Ω :=
      smul_mem_nonnegL2PairCone ht0_pos.le hgTrue_cone
    have hH_gt : contQuadH A m 500 250 gt < contQuadH A m 500 250 0 := by
      have hH0 : contQuadH A m 500 250 0 = ‖m‖ ^ 2 := by
        simp [contQuadH_def, contRegR_eq_norm_sq, contSepS_eq_inner]
      have hB_scal : contQuadFormQ A 500 250 gt = t₀ ^ 2 * contQuadFormQ A 500 250 gTrue := by
        rw [← contQuadFormBilin_diag, ← contQuadFormBilin_diag]
        simp only [gt, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have h_inner : ⟪m, A gt⟫_ℝ = t₀ * ‖m‖ ^ 2 := by
        rw [map_smul, real_inner_smul_right, show A gTrue = m from rfl, real_inner_self_eq_norm_sq]
      have hquad : contQuadH A m 500 250 gt =
          t₀ ^ 2 * contQuadFormQ A 500 250 gTrue - 2 * (t₀ * ‖m‖ ^ 2) + ‖m‖ ^ 2 := by
        rw [contQuadH_def, norm_sub_sq_real]
        have hQ_gt : ‖A gt‖ ^ 2 + 500 * contRegR gt + 250 * contSepS gt =
            contQuadFormQ A 500 250 gt :=
          (contQuadFormQ_def A 500 250 gt).symm
        linarith [hB_scal, h_inner, hQ_gt]
      have hval : t₀ ^ 2 * contQuadFormQ A 500 250 gTrue - 2 * (t₀ * ‖m‖ ^ 2) =
          -((‖m‖ ^ 2) ^ 2 / contQuadFormQ A 500 250 gTrue) := by
        dsimp [t₀]; have hne : contQuadFormQ A 500 250 gTrue ≠ 0 := hQ_pos.ne'; field_simp; ring
      rw [hquad, hval, hH0]
      have hpos_drop : 0 < (‖m‖ ^ 2) ^ 2 / contQuadFormQ A 500 250 gTrue :=
        div_pos (sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hm_ne))) hQ_pos
      linarith
    have hle := isMinOn_iff.mp hgStar_min gt (mem_univ _)
    rw [h0, contObjF_of_mem A m 500 250 (zero_mem_nonnegL2PairCone Ω),
      contObjF_of_mem A m 500 250 hgt_cone, EReal.coe_le_coe_iff] at hle
    linarith
  have hconv := discreteCont_tendsto_minimizers A m (α := 500) (β := 250) (by norm_num)
    (by norm_num) dyadicPixel measurableSet_dyadicPixel pairwise_disjoint_dyadicPixel
    iUnion_dyadicPixel volume_dyadicPixel_pos volume_dyadicPixel_lt_top dyadicPixel_diam_bound
    hgStarN_min hgStar_min
  exact ⟨not_finiteDimensional_dualEnergySpace_unitSquare, hm_ne,
    ⟨gStar, gStarN, hgStar_ne, hgStar_min, hgStarN_min, hconv.1, hconv.2⟩⟩

end ContinuumWitness

/-! ### 3. Compiling Lean Counterexamples for Formalization Notes -/

section Counterexamples

private lemma qpMatrixQ1_eq_zero_of_zero {ιM ιN : Type*} [Fintype ιM]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ (0 : Matrix ιM ιN ℝ) (0 : Matrix ιM ιN ℝ) = 0 := by
  classical
  rw [qpMatrixQ1_eq_kronecker]
  simp

private lemma ones_dotProduct_mulVec (M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) :
    (fun _ ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ ↦ (1 : ℝ)) =
      (M (0, 0) (0, 0) + M (0, 0) (1, 0)) + (M (1, 0) (0, 0) + M (1, 0) (1, 0)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma e0_dotProduct_mulVec (M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) :
    stackBlocks (1 : Fin 1 → ℝ) 0 ⬝ᵥ (M *ᵥ stackBlocks (1 : Fin 1 → ℝ) 0) =
      M (0, 0) (0, 0) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma vec10_ne_zero : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 :=
  fun h ↦ by simpa using congrFun h 0

/-- **Note 1 Counterexample (Theorem 2.1, `main.tex:414-415, 478, 513`)**:
assuming only `α > β`:
1. `(α = 1, β = -3, A = 0, m = 0)` makes `contObjF` unbounded below (`¬ ∃ g, IsMinOn ...`);
2. `(α = 1, β = -2, A = 0, m = 0)` admits distinct minimizers (`¬ ∃! g, IsMinOn ...`);
3. `(α = 1, β = -1, A = 0)` violates `Q(g) ≥ (α - β)‖g‖²` (`main.tex:478, 513`) on `L²_+(Ω)²`. -/
theorem disproof_erratum1_thm_discretecont :
    let Ω := unitSquare
    let A0 : DualEnergySpace Ω →L[ℝ] ℝ := 0
    (¬ ∃ g : DualEnergySpace Ω, IsMinOn (contObjF A0 0 1 (-3)) Set.univ g) ∧
    (¬ ∃! g : DualEnergySpace Ω, IsMinOn (contObjF A0 0 1 (-2)) Set.univ g) ∧
    (∃ g ∈ nonnegL2PairCone Ω,
      contQuadFormQ A0 1 (-1) g < ((1 : ℝ) - (-1)) * ‖g‖ ^ 2) := by
  dsimp only
  set Ω := unitSquare
  set A0 : DualEnergySpace Ω →L[ℝ] ℝ := 0
  have hΩ_ne : volume.restrict Ω Ω ≠ ⊤ :=
    ((Measure.restrict_apply_le Ω Ω).trans_lt (volume_unitSquare ▸ ENNReal.one_lt_top)).ne
  let f₁ : L2Omega Ω := indicatorConstLp 2 measurableSet_unitSquare hΩ_ne (1 : ℝ)
  have hf1_cone : f₁ ∈ nonnegL2Cone Ω := indicatorConstLp_one_unitSquare_mem_nonnegL2Cone hΩ_ne
  have hf1_norm_sq : ‖f₁‖ ^ 2 = 1 := norm_sq_indicatorConstLp_one_unitSquare hΩ_ne
  let g₁ : DualEnergySpace Ω := WithLp.toLp 2 (fun _ : Fin 2 ↦ f₁)
  have hg1_cone : g₁ ∈ nonnegL2PairCone Ω := ⟨hf1_cone, hf1_cone⟩
  have hg1_norm_sq : ‖g₁‖ ^ 2 = 2 := by
    rw [norm_sq_dualEnergySpace]
    change ‖f₁‖ ^ 2 + ‖f₁‖ ^ 2 = 2
    rw [hf1_norm_sq]
    norm_num
  have hS_g1 : contSepS g₁ = 1 := by
    rw [contSepS_eq_inner]
    change ⟪f₁, f₁⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hf1_norm_sq]
  have hQ_g1 (α β : ℝ) : contQuadFormQ A0 α β g₁ = 2 * α + β := by
    have hA0 : A0 g₁ = 0 := rfl
    rw [contQuadFormQ_def, contRegR_eq_norm_sq, hg1_norm_sq, hS_g1, hA0, norm_zero,
      zero_pow two_ne_zero]
    ring
  have hH_eq_Q (α β : ℝ) (g : DualEnergySpace Ω) :
      contQuadH A0 0 α β g = contQuadFormQ A0 α β g := by
    have hAg : A0 g = 0 := rfl
    rw [contQuadH_def, contQuadFormQ_def, hAg, sub_zero]
  have h1 : ¬ ∃ g : DualEnergySpace Ω, IsMinOn (contObjF A0 0 1 (-3)) Set.univ g := by
    rintro ⟨g, hg⟩
    by_cases hmem : g ∈ nonnegL2PairCone Ω
    · set r := contQuadH A0 0 1 (-3) g
      let t : ℝ := |r| + 1
      have hgt_cone : t • g₁ ∈ nonnegL2PairCone Ω :=
        smul_mem_nonnegL2PairCone (by positivity) hg1_cone
      have hle := isMinOn_iff.mp hg (t • g₁) (mem_univ _)
      rw [contObjF_of_mem A0 0 1 (-3) hmem, contObjF_of_mem A0 0 1 (-3) hgt_cone,
        EReal.coe_le_coe_iff, hH_eq_Q (1 : ℝ) (-3) (t • g₁), ← contQuadFormBilin_diag] at hle
      have hbil : contQuadFormBilin A0 (1 : ℝ) (-3) (t • g₁) (t • g₁) = -(t ^ 2) := by
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          contQuadFormBilin_diag, hQ_g1]
        ring
      have hr : r ≤ -(t ^ 2) := by rwa [hbil] at hle
      dsimp only [t] at hr
      nlinarith [neg_abs_le r, abs_nonneg r]
    · have hle := isMinOn_iff.mp hg (0 : DualEnergySpace Ω) (mem_univ _)
      rw [contObjF_of_notMem A0 0 1 (-3) hmem,
        contObjF_of_mem A0 0 1 (-3) (zero_mem_nonnegL2PairCone Ω)] at hle
      exact not_le_of_gt (EReal.coe_lt_top (contQuadH A0 0 1 (-3) 0)) hle
  have h2 : ¬ ∃! g : DualEnergySpace Ω, IsMinOn (contObjF A0 0 1 (-2)) Set.univ g := by
    have hH_diff_sq (g : DualEnergySpace Ω) : contQuadH A0 0 1 (-2) g = ‖g 0 - g 1‖ ^ 2 := by
      have hAg : A0 g = 0 := rfl
      rw [contQuadH_def, contRegR_eq_norm_sq, norm_sq_dualEnergySpace, contSepS_eq_inner,
        hAg, sub_zero, norm_zero, norm_sub_sq_real]
      ring
    have hmin_of_zero {u : DualEnergySpace Ω} (hu : u ∈ nonnegL2PairCone Ω)
        (hu0 : contQuadH A0 0 1 (-2) u = 0) :
        IsMinOn (contObjF A0 0 1 (-2)) Set.univ u := by
      rw [isMinOn_iff]
      intro h _
      rw [contObjF_of_mem A0 0 1 (-2) hu, hu0]
      by_cases hh : h ∈ nonnegL2PairCone Ω
      · rw [contObjF_of_mem A0 0 1 (-2) hh, EReal.coe_le_coe_iff, hH_diff_sq]
        exact sq_nonneg _
      · rw [contObjF_of_notMem A0 0 1 (-2) hh]; exact le_top
    have h0_min := hmin_of_zero (zero_mem_nonnegL2PairCone Ω) (by rw [hH_diff_sq]; simp)
    have hg1_min := hmin_of_zero hg1_cone (by
      rw [hH_diff_sq]
      change ‖f₁ - f₁‖ ^ 2 = 0
      rw [sub_self, norm_zero, zero_pow two_ne_zero])
    rintro ⟨g, _, huniq⟩
    have hg0 : g₁ = 0 := (huniq g₁ hg1_min).trans (huniq 0 h0_min).symm
    rw [hg0, norm_zero, zero_pow two_ne_zero] at hg1_norm_sq
    norm_num at hg1_norm_sq
  have h3 : ∃ g ∈ nonnegL2PairCone Ω,
      contQuadFormQ A0 1 (-1) g < ((1 : ℝ) - (-1)) * ‖g‖ ^ 2 := by
    refine ⟨g₁, hg1_cone, ?_⟩
    rw [hQ_g1, hg1_norm_sq]; norm_num
  exact ⟨h1, h2, h3⟩

/-- **Note 2 Counterexample (Lemma 3.2, `main.tex:607`, and Lemma 3.3, `main.tex:703`)**:
omitting `-α ≤ β`, `0 ≤ ρL, ρH`, or `0 < g, s` breaks the claims:
1. `(α = 1, β = -2)` satisfies `β ≤ α` yet violates `K.PosSemidef`, `Q.PosSemidef`, `ConvexOn`
   of `qpObjective` and `ipVariationalFunctional`, and `M.PosDef` / `P.PosDef`;
2. `ρL = -10` violates `P.PosDef` even when `0 ≤ β ≤ α`, `0 ≤ ρH`, and `0 < g, s`;
3. `s = -10, g = 1` violates `M.PosDef` and `P.PosDef` even when `0 ≤ β ≤ α` and `0 ≤ ρL, ρH`. -/
theorem disproof_erratum2_lemmaconvex_and_pd :
    let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
    let m0 : Fin 2 × Fin 1 → ℝ := 0
    let pos1 : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
    let neg10 : Fin 2 × Fin 1 → ℝ := fun _ ↦ -10
    ((-2 : ℝ) ≤ 1 ∧
      ¬ (regKernelK 1 (-2)).PosSemidef ∧
      ¬ (qpMatrixQ 0 0 0 0 A0 A0 1 (-2)).PosSemidef ∧
      ¬ ConvexOn ℝ (nonnegCone (Fin 2 × Fin 1)) (qpObjective 0 0 0 0 A0 A0 m0 1 (-2)) ∧
      ¬ ConvexOn ℝ (nonnegCone (Fin 2 × Fin 1))
        (ipVariationalFunctional 0 0 0 0 A0 A0 m0 1 (-2)) ∧
      ¬ (normalEqMatrix 0 0 0 0 A0 A0 1 (-2) pos1 pos1).PosDef ∧
      ¬ (preconditionerMatrix 0 0 0 0 1 (-2) 0 0 pos1 pos1).PosDef) ∧
    ¬ (preconditionerMatrix 1 0 0 0 1 0 (-10) 0 pos1 pos1).PosDef ∧
    (¬ (normalEqMatrix 1 0 0 0 A0 A0 1 0 pos1 neg10).PosDef ∧
      ¬ (preconditionerMatrix 1 0 0 0 1 0 0 0 pos1 neg10).PosDef) := by
  dsimp only
  set A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  set m0 : Fin 2 × Fin 1 → ℝ := 0
  set pos1 : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
  set neg10 : Fin 2 × Fin 1 → ℝ := fun _ ↦ -10
  have hpos1_ne : pos1 ≠ 0 := fun h ↦ by simpa [pos1] using congrFun h (0, 0)
  have hQ_pos1 : pos1 ⬝ᵥ (qpMatrixQ 0 0 0 0 A0 A0 1 (-2) *ᵥ pos1) = -2 := by
    dsimp only [A0, pos1]
    rw [qpMatrixQ_def, qpMatrixQ1_eq_zero_of_zero, zero_add, ones_dotProduct_mulVec]
    simp only [qpMatrixQ2_apply_zero_zero, qpMatrixQ2_apply_zero_one, qpMatrixQ2_apply_one_zero,
      qpMatrixQ2_apply_one_one, ↓reduceIte]
    norm_num
  have hQ_dot (c : ℝ) : (c • pos1) ⬝ᵥ
      (qpMatrixQ 0 0 0 0 A0 A0 1 (-2) *ᵥ (c • pos1)) = -2 * c ^ 2 := by
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hQ_pos1]
    ring
  have hK_not : ¬ (regKernelK 1 (-2)).PosSemidef := fun h ↦ by
    have := (posSemidef_regKernelK_iff 1 (-2)).mp h
    linarith
  have hQ_not : ¬ (qpMatrixQ 0 0 0 0 A0 A0 1 (-2)).PosSemidef := fun h ↦ by
    have hnn := h.dotProduct_mulVec_nonneg pos1
    rw [star_trivial, hQ_pos1] at hnn
    linarith
  have hf0 : qpObjective 0 0 0 0 A0 A0 m0 1 (-2) 0 = 0 := by simp [qpObjective_def]
  have hf1 : qpObjective 0 0 0 0 A0 A0 m0 1 (-2) pos1 = -1 := by
    rw [qpObjective_def, show m0 = 0 from rfl, zero_dotProduct, neg_zero, zero_add, hQ_pos1]
    norm_num
  have hfmid : qpObjective 0 0 0 0 A0 A0 m0 1 (-2)
      ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • pos1) = -1 / 4 := by
    rw [smul_zero, zero_add, qpObjective_def, show m0 = 0 from rfl, zero_dotProduct, neg_zero,
      zero_add, hQ_dot (1 / 2)]
    norm_num
  have h0_mem : (0 : Fin 2 × Fin 1 → ℝ) ∈ nonnegCone _ := zero_mem_nonnegCone _
  have h1_mem : pos1 ∈ nonnegCone _ := fun _ ↦ zero_le_one
  have hqp_not : ¬ ConvexOn ℝ (nonnegCone (Fin 2 × Fin 1))
      (qpObjective 0 0 0 0 A0 A0 m0 1 (-2)) := fun hc ↦ by
    have hconv := hc.2 h0_mem h1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [hf0, hf1, hfmid] at hconv
    linarith
  have hip_not : ¬ ConvexOn ℝ (nonnegCone (Fin 2 × Fin 1))
      (ipVariationalFunctional 0 0 0 0 A0 A0 m0 1 (-2)) := fun hc ↦ by
    have hconv := hc.2 h0_mem h1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [ipVariationalFunctional_eq_add_two_mul_qpObjective, m0, dotProduct_zero, zero_add,
      smul_eq_mul] at hconv
    rw [hf0, hf1, hfmid] at hconv
    linarith
  have hM_not1 : ¬ (normalEqMatrix 0 0 0 0 A0 A0 1 (-2) pos1 pos1).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos hpos1_ne
    rw [star_trivial, normalEqMatrix_def, Matrix.add_mulVec, dotProduct_add, hQ_pos1] at hpos
    have hinv : pos1 ⬝ᵥ (invDiagMulDiag pos1 pos1 *ᵥ pos1) = 2 := by
      dsimp only [pos1]
      rw [ones_dotProduct_mulVec]
      simp only [invDiagMulDiag_apply, ↓reduceIte, Prod.mk.injEq, Fin.zero_ne_one, false_and,
        Fin.zero_ne_one.symm]
      norm_num
    linarith
  have hP_not1 : ¬ (preconditionerMatrix 0 0 0 0 1 (-2) 0 0 pos1 pos1).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos hpos1_ne
    rw [star_trivial] at hpos
    have hval : pos1 ⬝ᵥ (preconditionerMatrix 0 0 0 0 1 (-2) 0 0 pos1 pos1 *ᵥ pos1) = 0 := by
      dsimp only [pos1]
      rw [ones_dotProduct_mulVec, preconditionerMatrix_def]
      simp only [diagBlockMatrix_apply_zero_zero, diagBlockMatrix_apply_zero_one,
        diagBlockMatrix_apply_one_zero, diagBlockMatrix_apply_one_one, ↓reduceIte]
      norm_num
    linarith
  let e₀ : Fin 2 × Fin 1 → ℝ := stackBlocks (1 : Fin 1 → ℝ) 0
  have he0_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h (0, 0)
  have hP_not_rho : ¬ (preconditionerMatrix 1 0 0 0 1 0 (-10) 0 pos1 pos1).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos he0_ne
    rw [star_trivial] at hpos
    have hval : e₀ ⬝ᵥ (preconditionerMatrix 1 0 0 0 1 0 (-10) 0 pos1 pos1 *ᵥ e₀) = -8 := by
      dsimp only [e₀]
      rw [e0_dotProduct_mulVec, preconditionerMatrix_def, diagBlockMatrix_apply_zero_zero]
      dsimp only [pos1]
      norm_num
    linarith
  have hM_not_s : ¬ (normalEqMatrix 1 0 0 0 A0 A0 1 0 pos1 neg10).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos he0_ne
    rw [star_trivial] at hpos
    have hval : e₀ ⬝ᵥ (normalEqMatrix 1 0 0 0 A0 A0 1 0 pos1 neg10 *ᵥ e₀) = -9 := by
      dsimp only [e₀, A0]
      rw [e0_dotProduct_mulVec, normalEqMatrix_def, Matrix.add_apply, qpMatrixQ_def,
        Matrix.add_apply, qpMatrixQ1_eq_zero_of_zero, Matrix.zero_apply, zero_add,
        qpMatrixQ2_apply_zero_zero, invDiagMulDiag_apply]
      dsimp only [pos1, neg10]
      norm_num
    linarith
  have hP_not_s : ¬ (preconditionerMatrix 1 0 0 0 1 0 0 0 pos1 neg10).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos he0_ne
    rw [star_trivial] at hpos
    have hval : e₀ ⬝ᵥ (preconditionerMatrix 1 0 0 0 1 0 0 0 pos1 neg10 *ᵥ e₀) = -9 := by
      dsimp only [e₀]
      rw [e0_dotProduct_mulVec, preconditionerMatrix_def, diagBlockMatrix_apply_zero_zero]
      dsimp only [pos1, neg10]
      norm_num
    linarith
  exact ⟨⟨by norm_num, hK_not, hQ_not, hqp_not, hip_not, hM_not1, hP_not1⟩, hP_not_rho,
    hM_not_s, hP_not_s⟩

/-- **Note 3 Counterexample (Lemma 3.4, `main.tex:719`, and Lemma 3.5, line `760`)**:
omitting `0 ≤ β`, `ρ ≤ ‖A‖ ^ 2` (respectively `ρL ≤ ‖AL‖ ^ 2, ρH ≤ ‖AH‖ ^ 2`), and strict
denominator positivity `0 < ρ * λ_F + α - β` (respectively `0 < λ_ρ + α - β`) makes both the
identical-geometry and non-identical-geometry eigenvalue bounds fail even when `-α ≤ β ≤ α`,
`0 ≤ ρ`, and `0 < g, s`:
1. `(α = 2, β = -1, A = 1, ρ = 1)` gives `1 ∈ spectrum ℝ (P⁻¹ * M)` strictly below the
   claimed lower bound `3 / 2`;
2. `(α = 2, β = 1, A = 0, ρ = 10)` gives `11 / 21 ∈ spectrum ℝ (P⁻¹ * M)` strictly above the
   claimed upper bound `3 / 11`;
3. `(c₁₁ = 1, c₁₂ = c₂₁ = c₂₂ = 0, A = 1, α = 1, β = 1, ρ = 1)` causes zero denominator
   `ρ * λ_F + α - β = 0 = λ_ρ + α - β` with `1 ∈ spectrum ℝ (P⁻¹ * M)` exceeding `0`. -/
theorem disproof_erratum3_spectral_bounds :
    let A1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
    let pos1 : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
    let ten : Fin 2 × Fin 1 → ℝ := fun _ ↦ 10
    let hF1 := isSymm_coeffMatrixF 1 0 0 1
    let hMρ1 := isSymm_mixedCoeffMatrix 1 0 0 1 1 1
    let hMρ10 := isSymm_mixedCoeffMatrix 1 0 0 1 10 10
    let hFL := isSymm_coeffMatrixL 1 0
    let hFH := isSymm_coeffMatrixH 0 1
    let hF0 := isSymm_coeffMatrixF 1 0 0 0
    let hMρ0 := isSymm_mixedCoeffMatrix 1 0 0 0 1 1
    let hFL0 := isSymm_coeffMatrixL 1 0
    let hFH0 := isSymm_coeffMatrixH 0 0
    ((1 : ℝ) ∈ spectrum ℝ ((preconditionerMatrix 1 0 0 1 2 (-1) 1 1 pos1 pos1)⁻¹ *
        normalEqMatrix 1 0 0 1 A1 A1 2 (-1) pos1 pos1) ∧
      (1 : ℝ) ∉ Set.Icc ((2 - (-1)) / (1 * hF1.maxEigenvalue + 2 + (-1)))
        ((‖A1‖ ^ 2 * hF1.maxEigenvalue + 2 + (-1)) / (1 * hF1.minEigenvalue + 2 - (-1))) ∧
      (1 : ℝ) ∉ Set.Icc ((2 - (-1)) / (hMρ1.maxEigenvalue + 2 + (-1)))
        ((‖A1‖ ^ 2 * hFL.maxEigenvalue + ‖A1‖ ^ 2 * hFH.maxEigenvalue + 2 + (-1)) /
          (hMρ1.minEigenvalue + 2 - (-1)))) ∧
    ((11 / 21 : ℝ) ∈ spectrum ℝ ((preconditionerMatrix 1 0 0 1 2 1 10 10 pos1 ten)⁻¹ *
        normalEqMatrix 1 0 0 1 A0 A0 2 1 pos1 ten) ∧
      (11 / 21 : ℝ) ∉ Set.Icc ((2 - 1) / (10 * hF1.maxEigenvalue + 2 + 1))
        ((‖A0‖ ^ 2 * hF1.maxEigenvalue + 2 + 1) / (10 * hF1.minEigenvalue + 2 - 1)) ∧
      (11 / 21 : ℝ) ∉ Set.Icc ((2 - 1) / (hMρ10.maxEigenvalue + 2 + 1))
        ((‖A0‖ ^ 2 * hFL.maxEigenvalue + ‖A0‖ ^ 2 * hFH.maxEigenvalue + 2 + 1) /
          (hMρ10.minEigenvalue + 2 - 1))) ∧
    ((1 : ℝ) ∈ spectrum ℝ ((preconditionerMatrix 1 0 0 0 1 1 1 1 pos1 pos1)⁻¹ *
        normalEqMatrix 1 0 0 0 A1 A1 1 1 pos1 pos1) ∧
      1 * hF0.minEigenvalue + 1 - 1 = 0 ∧
      hMρ0.minEigenvalue + 1 - 1 = 0 ∧
      (1 : ℝ) ∉ Set.Icc ((1 - 1) / (1 * hF0.maxEigenvalue + 1 + 1))
        ((‖A1‖ ^ 2 * hF0.maxEigenvalue + 1 + 1) / (1 * hF0.minEigenvalue + 1 - 1)) ∧
      (1 : ℝ) ∉ Set.Icc ((1 - 1) / (hMρ0.maxEigenvalue + 1 + 1))
        ((‖A1‖ ^ 2 * hFL0.maxEigenvalue + ‖A1‖ ^ 2 * hFH0.maxEigenvalue + 1 + 1) /
          (hMρ0.minEigenvalue + 1 - 1))) := by
  dsimp only
  set A1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  set A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  set pos1 : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
  set ten : Fin 2 × Fin 1 → ℝ := fun _ ↦ 10
  have hpos1_ne : pos1 ≠ 0 := fun h ↦ by simpa [pos1] using congrFun h (0, 0)
  have hF1_eq : coeffMatrixF 1 0 0 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hF1_min : (isSymm_coeffMatrixF 1 0 0 1).minEigenvalue = 1 :=
    le_antisymm ((isSymm_coeffMatrixF 1 0 0 1).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec10_ne_zero (by simp [hF1_eq])).1
      ((isSymm_coeffMatrixF 1 0 0 1).le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
        simp [hF1_eq])
  have hF1_max : (isSymm_coeffMatrixF 1 0 0 1).maxEigenvalue = 1 :=
    le_antisymm ((isSymm_coeffMatrixF 1 0 0 1).maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
        simp [hF1_eq])
      ((isSymm_coeffMatrixF 1 0 0 1).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec10_ne_zero (by simp [hF1_eq])).2
  have hMρ1_eq : mixedCoeffMatrix 1 0 0 1 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMρ1_max : (isSymm_mixedCoeffMatrix 1 0 0 1 1 1).maxEigenvalue = 1 :=
    le_antisymm ((isSymm_mixedCoeffMatrix 1 0 0 1 1 1).maxEigenvalue_le_of_forall_le_dotProduct
        fun x ↦ by simp [hMρ1_eq])
      ((isSymm_mixedCoeffMatrix 1 0 0 1 1 1).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec10_ne_zero (by simp [hMρ1_eq])).2
  have hMρ10_eq : mixedCoeffMatrix 1 0 0 1 10 10 = (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMρ10_min : (isSymm_mixedCoeffMatrix 1 0 0 1 10 10).minEigenvalue = 10 :=
    le_antisymm ((isSymm_mixedCoeffMatrix 1 0 0 1 10 10).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec10_ne_zero (by rw [hMρ10_eq, Matrix.smul_mulVec, Matrix.one_mulVec])).1
      ((isSymm_mixedCoeffMatrix 1 0 0 1 10 10).le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
        rw [hMρ10_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
  have h1_unit := isUnit_preconditionerMatrix 1 0 0 1 (α := 2) (β := -1) (ρL := 1) (ρH := 1)
    (g := pos1) (s := pos1) (by norm_num) zero_le_one zero_le_one
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  have hMP_eq1 : normalEqMatrix 1 0 0 1 A1 A1 2 (-1) pos1 pos1 =
      preconditionerMatrix 1 0 0 1 2 (-1) 1 1 pos1 pos1 := by
    rw [normalEqMatrix_eq_kronecker_of_eq _ _ _ _ rfl,
      preconditionerMatrix_eq_kronecker_of_eq _ _ _ _ _ _ rfl]
    simp [A1]
  have h1_spec : (1 : ℝ) ∈ spectrum ℝ ((preconditionerMatrix 1 0 0 1 2 (-1) 1 1 pos1 pos1)⁻¹ *
      normalEqMatrix 1 0 0 1 A1 A1 2 (-1) pos1 pos1) := by
    refine (isGenEigenpair_iff_mem_spectrum h1_unit 1).mp ?_
    exact ⟨pos1, isGenEigenpair_iff.mpr ⟨hpos1_ne, by rw [hMP_eq1, one_smul]⟩⟩
  have h1_nmem_id : (1 : ℝ) ∉ Set.Icc
      ((2 - (-1)) / (1 * (isSymm_coeffMatrixF 1 0 0 1).maxEigenvalue + 2 + (-1)))
      ((‖A1‖ ^ 2 * (isSymm_coeffMatrixF 1 0 0 1).maxEigenvalue + 2 + (-1)) /
        (1 * (isSymm_coeffMatrixF 1 0 0 1).minEigenvalue + 2 - (-1))) := by
    rintro ⟨hlo, -⟩
    rw [hF1_max] at hlo
    norm_num at hlo
  have h1_nmem_nonid : (1 : ℝ) ∉ Set.Icc
      ((2 - (-1)) / ((isSymm_mixedCoeffMatrix 1 0 0 1 1 1).maxEigenvalue + 2 + (-1)))
      ((‖A1‖ ^ 2 * (isSymm_coeffMatrixL 1 0).maxEigenvalue +
          ‖A1‖ ^ 2 * (isSymm_coeffMatrixH 0 1).maxEigenvalue + 2 + (-1)) /
        ((isSymm_mixedCoeffMatrix 1 0 0 1 1 1).minEigenvalue + 2 - (-1))) := by
    rintro ⟨hlo, -⟩
    rw [hMρ1_max] at hlo
    norm_num at hlo
  have h2_unit := isUnit_preconditionerMatrix 1 0 0 1 (α := 2) (β := 1) (ρL := 10) (ρH := 10)
    (g := pos1) (s := ten) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ zero_lt_one) (fun _ ↦ by dsimp [ten]; positivity)
  let v2 : Fin 2 × Fin 1 → ℝ := stackBlocks (1 : Fin 1 → ℝ) (-1)
  have hv2_ne : v2 ≠ 0 := fun h ↦ by simpa [v2] using congrFun h (0, 0)
  have hv2_eig : IsGenEigenpair (normalEqMatrix 1 0 0 1 A0 A0 2 1 pos1 ten)
      (preconditionerMatrix 1 0 0 1 2 1 10 10 pos1 ten) (11 / 21) v2 := by
    rw [isGenEigenpair_iff]
    refine ⟨hv2_ne, ?_⟩
    dsimp only [A0]
    rw [normalEqMatrix_def, qpMatrixQ_def, qpMatrixQ1_eq_zero_of_zero, zero_add,
      Matrix.add_mulVec, preconditionerMatrix_def, diagBlockMatrix_mulVec, invDiagMulDiag_def]
    ext ⟨a, i⟩
    fin_cases i
    fin_cases a
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v2, pos1, ten]
      norm_num
    · change (qpMatrixQ2 (Fin 1) 2 1 *ᵥ v2 +
          (Matrix.diagonal fun i ↦ ten i / pos1 i) *ᵥ v2) (1, 0) =
        (11 / 21 : ℝ) * ((1 * 0 * 10 + 0 * 1 * 10 + 1) * v2 (0, 0) +
          (0 ^ 2 * 10 + 1 ^ 2 * 10 + 2 + ten (1, 0) / pos1 (1, 0)) * v2 (1, 0))
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v2, pos1, ten]
      norm_num
  have h2_spec : (11 / 21 : ℝ) ∈ spectrum ℝ
      ((preconditionerMatrix 1 0 0 1 2 1 10 10 pos1 ten)⁻¹ *
        normalEqMatrix 1 0 0 1 A0 A0 2 1 pos1 ten) :=
    (isGenEigenpair_iff_mem_spectrum h2_unit (11 / 21)).mp ⟨v2, hv2_eig⟩
  have h2_nmem_id : (11 / 21 : ℝ) ∉ Set.Icc
      ((2 - 1) / (10 * (isSymm_coeffMatrixF 1 0 0 1).maxEigenvalue + 2 + 1))
      ((‖A0‖ ^ 2 * (isSymm_coeffMatrixF 1 0 0 1).maxEigenvalue + 2 + 1) /
        (10 * (isSymm_coeffMatrixF 1 0 0 1).minEigenvalue + 2 - 1)) := by
    rintro ⟨-, hhi⟩
    rw [hF1_min] at hhi
    simp only [A0, norm_zero] at hhi
    norm_num at hhi
  have h2_nmem_nonid : (11 / 21 : ℝ) ∉ Set.Icc
      ((2 - 1) / ((isSymm_mixedCoeffMatrix 1 0 0 1 10 10).maxEigenvalue + 2 + 1))
      ((‖A0‖ ^ 2 * (isSymm_coeffMatrixL 1 0).maxEigenvalue +
          ‖A0‖ ^ 2 * (isSymm_coeffMatrixH 0 1).maxEigenvalue + 2 + 1) /
        ((isSymm_mixedCoeffMatrix 1 0 0 1 10 10).minEigenvalue + 2 - 1)) := by
    rintro ⟨-, hhi⟩
    rw [hMρ10_min] at hhi
    simp only [A0, norm_zero] at hhi
    norm_num at hhi
  have h3_unit := isUnit_preconditionerMatrix 1 0 0 0 (α := 1) (β := 1) (ρL := 1) (ρH := 1)
    (g := pos1) (s := pos1) (by norm_num) zero_le_one zero_le_one
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  have hMP_eq3 : normalEqMatrix 1 0 0 0 A1 A1 1 1 pos1 pos1 =
      preconditionerMatrix 1 0 0 0 1 1 1 1 pos1 pos1 := by
    rw [normalEqMatrix_eq_kronecker_of_eq _ _ _ _ rfl,
      preconditionerMatrix_eq_kronecker_of_eq _ _ _ _ _ _ rfl]
    simp [A1]
  have h3_spec : (1 : ℝ) ∈ spectrum ℝ ((preconditionerMatrix 1 0 0 0 1 1 1 1 pos1 pos1)⁻¹ *
      normalEqMatrix 1 0 0 0 A1 A1 1 1 pos1 pos1) := by
    refine (isGenEigenpair_iff_mem_spectrum h3_unit 1).mp ?_
    exact ⟨pos1, isGenEigenpair_iff.mpr ⟨hpos1_ne, by rw [hMP_eq3, one_smul]⟩⟩
  have hF0_eq : coeffMatrixF 1 0 0 0 = coeffMatrixL 1 0 := by
    rw [coeffMatrixF_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hF0_min : (isSymm_coeffMatrixF 1 0 0 0).minEigenvalue = 0 := by
    simp_rw [hF0_eq]; exact minEigenvalue_coeffMatrixL 1 0
  have hMρ0_eq : mixedCoeffMatrix 1 0 0 0 1 1 = coeffMatrixL 1 0 := by
    rw [mixedCoeffMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMρ0_min : (isSymm_mixedCoeffMatrix 1 0 0 0 1 1).minEigenvalue = 0 := by
    simp_rw [hMρ0_eq]; exact minEigenvalue_coeffMatrixL 1 0
  have hden0_id : 1 * (isSymm_coeffMatrixF 1 0 0 0).minEigenvalue + 1 - 1 = 0 := by
    rw [hF0_min]; ring
  have hden0_nonid : (isSymm_mixedCoeffMatrix 1 0 0 0 1 1).minEigenvalue + 1 - 1 = 0 := by
    rw [hMρ0_min]; ring
  have h3_nmem_id : (1 : ℝ) ∉ Set.Icc
      ((1 - 1) / (1 * (isSymm_coeffMatrixF 1 0 0 0).maxEigenvalue + 1 + 1))
      ((‖A1‖ ^ 2 * (isSymm_coeffMatrixF 1 0 0 0).maxEigenvalue + 1 + 1) /
        (1 * (isSymm_coeffMatrixF 1 0 0 0).minEigenvalue + 1 - 1)) := by
    rintro ⟨-, hhi⟩
    rw [hden0_id, div_zero] at hhi
    norm_num at hhi
  have h3_nmem_nonid : (1 : ℝ) ∉ Set.Icc
      ((1 - 1) / ((isSymm_mixedCoeffMatrix 1 0 0 0 1 1).maxEigenvalue + 1 + 1))
      ((‖A1‖ ^ 2 * (isSymm_coeffMatrixL 1 0).maxEigenvalue +
          ‖A1‖ ^ 2 * (isSymm_coeffMatrixH 0 0).maxEigenvalue + 1 + 1) /
        ((isSymm_mixedCoeffMatrix 1 0 0 0 1 1).minEigenvalue + 1 - 1)) := by
    rintro ⟨-, hhi⟩
    rw [hden0_nonid, div_zero] at hhi
    norm_num at hhi
  exact ⟨⟨h1_spec, h1_nmem_id, h1_nmem_nonid⟩, ⟨h2_spec, h2_nmem_id, h2_nmem_nonid⟩,
    ⟨h3_spec, hden0_id, hden0_nonid, h3_nmem_id, h3_nmem_nonid⟩⟩

/-- **Note 4 Counterexample (Lemma 3.1, `main.tex:600-603`)**:
without symmetry or polynomial splitting, the real `2 × 2` rotation matrix `T = [[0, -1], [1, 0]]`
satisfies `spectrum ℝ T = ∅`, whereas `(1 : ℝ) ∈ spectrum ℝ (T ⊗ₖ T)`. -/
theorem disproof_erratum4_kroneig_real :
    let T : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    spectrum ℝ T = ∅ ∧ (1 : ℝ) ∈ spectrum ℝ (T ⊗ₖ T) ∧
      ¬ (∀ lam ∈ spectrum ℝ (T ⊗ₖ T),
        ∃ t ∈ spectrum ℝ T, ∃ z ∈ spectrum ℝ T, lam = t * z) := by
  dsimp only
  set T : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hT_empty : spectrum ℝ T = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨v, hv_ne, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp ht
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    have hv1 : v 1 = 0 := by
      have hsq : (t ^ 2 + 1) * v 1 = 0 := by linear_combination -h0 - t * h1
      exact (mul_eq_zero.mp hsq).resolve_left (by positivity)
    have hv0 : v 0 = 0 := by rw [h1, hv1, mul_zero]
    exact hv_ne (by ext i; fin_cases i <;> simp [hv0, hv1])
  have hTT_one : (1 : ℝ) ∈ spectrum ℝ (T ⊗ₖ T) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    let v : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = p.2 then 1 else 0
    refine ⟨v, fun h0 ↦ by simpa [v] using congrFun h0 (0, 0), ?_⟩
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [T, v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine ⟨hT_empty, hTT_one, fun h ↦ ?_⟩
  obtain ⟨t, ht, -, -, -⟩ := h 1 hTT_one
  rw [hT_empty] at ht
  exact ht

end Counterexamples

end Papers.arxiv_2107_03535
