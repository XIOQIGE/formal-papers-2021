module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.DiskSpectralDecay
public import PaperLib.Optimization.Control.DiscreteLyapunov.Hermitian
public import PaperLib.Optimization.SteepestDescent.RootConvergence
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Quantities and Root-Convergence Rates for Complex Matrix Iterations

Core spectral invariants and R-linear / order-`r` R-superlinear matrix convergence rates from
Section 1 and Section 2 of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean axioms:

1. **Spectral quantities**: `spectralRadiusReal` ($\rho(M)$), `minSpectrumNorm` ($\mu(M)$), and
   compatibility with `Matrix.spectralRadiusInOpenUnitDisk` ($\rho_{\mathbb{D}}(M)$), Schur
   stability, and reciprocal eigenvalues (`spectralRadiusReal M⁻¹ = (minSpectrumNorm M)⁻¹`).
2. **Matrix root-convergence rates**: `matrixRootFactor`, `ConvergesAtLeastRLinearlyTo`,
   `matrixOrderRootFactor`, and `ConvergesAtLeastRSuperlinearlyOrderTo`,
   with exponential-subsequence rate transfer for $X_{r^k}$ and $X_{r^k - 1}$.

## Main declarations

- `Papers.arxiv_2111_08923.spectralRadiusReal`, `Papers.arxiv_2111_08923.minSpectrumNorm`,
  `Papers.arxiv_2111_08923.spectralRadiusReal_inv`,
  `Papers.arxiv_2111_08923.one_lt_minSpectrumNorm_iff_isComplexSchurStable_inv`,
  `Papers.arxiv_2111_08923.one_le_minSpectrumNorm_iff_spectralRadiusReal_inv_le_one`.
- `Papers.arxiv_2111_08923.matrixRootFactor`,
  `Papers.arxiv_2111_08923.ConvergesAtLeastRLinearlyTo`,
  `Papers.arxiv_2111_08923.matrixOrderRootFactor`,
  `Papers.arxiv_2111_08923.ConvergesAtLeastRSuperlinearlyOrderTo`,
  `Papers.arxiv_2111_08923.matrixOrderRootFactor_pow_le`,
  `Papers.arxiv_2111_08923.matrixOrderRootFactor_pow_sub_one_le`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- Section 1 (`L95–101`): $\rho(M)$, $\mu(M)$, and $\rho_{\mathbb{D}}(M)$.
- `\label{def-Rconv}` (`L187–197`): R-linear and order-`r` R-superlinear matrix convergence.

## Formalization notes

None in this module; see `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix ComplexOrder ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

/-! ### 1. Spectral radius and minimum eigenvalue modulus -/

section SpectralRadiusBase

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma spectralRadius_ne_top (M : Matrix n n ℂ) : spectralRadius ℂ M ≠ ⊤ := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (‖M‖ * ‖(1 : Matrix n n ℂ)‖))
    ENNReal.ofReal_ne_top (iSup₂_le fun z hz ↦ ?_)
  have h := ENNReal.ofReal_le_ofReal (spectrum.norm_le_norm_mul_of_mem hz)
  rwa [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] at h

omit [DecidableEq n] in
/-- Real-valued spectral radius $\rho(M)$ of a complex square matrix `M`. -/
noncomputable def spectralRadiusReal (M : Matrix n n ℂ) : ℝ :=
  (spectralRadius ℂ M).toReal

omit [DecidableEq n] in
/-- Definitional unfolding of `spectralRadiusReal`. -/
theorem spectralRadiusReal_def (M : Matrix n n ℂ) :
    spectralRadiusReal M = (spectralRadius ℂ M).toReal := by rfl

omit [DecidableEq n] in
/-- `ENNReal.ofReal (spectralRadiusReal M)` recovers `spectralRadius ℂ M`. -/
@[simp, grind =]
theorem ofReal_spectralRadiusReal (M : Matrix n n ℂ) :
    ENNReal.ofReal (spectralRadiusReal M) = spectralRadius ℂ M :=
  ENNReal.ofReal_toReal (spectralRadius_ne_top M)

omit [DecidableEq n] in
/-- The real spectral radius `spectralRadiusReal M` is nonnegative. -/
@[simp]
theorem spectralRadiusReal_nonneg (M : Matrix n n ℂ) : 0 ≤ spectralRadiusReal M :=
  ENNReal.toReal_nonneg

omit [DecidableEq n] in
/-- The spectral radius of the zero matrix is `0`. -/
@[simp, grind =]
theorem spectralRadiusReal_zero : spectralRadiusReal (0 : Matrix n n ℂ) = 0 := by
  simp [spectralRadiusReal_def]

/-- Minimum eigenvalue modulus $\mu(M) := \min \{|\lambda| : \lambda \in \sigma(M)\}$
(`0` when the spectrum is empty). -/
noncomputable def minSpectrumNorm (M : Matrix n n ℂ) : ℝ :=
  sInf (norm '' spectrum ℂ M)

/-- Definitional unfolding of `minSpectrumNorm`. -/
theorem minSpectrumNorm_def (M : Matrix n n ℂ) :
    minSpectrumNorm M = sInf (norm '' spectrum ℂ M) := by rfl

/-- `minSpectrumNorm M = sInf (norm '' spectrum ℂ M)`. -/
theorem minSpectrumNorm_eq_sInf (M : Matrix n n ℂ) :
    minSpectrumNorm M = sInf (norm '' spectrum ℂ M) := by rfl

/-- `minSpectrumNorm M` is nonnegative. -/
@[simp]
theorem minSpectrumNorm_nonneg (M : Matrix n n ℂ) : 0 ≤ minSpectrumNorm M := by
  rw [minSpectrumNorm_def]
  exact Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z

/-- `minSpectrumNorm M` bounds the modulus of every `lam ∈ spectrum ℂ M` from below. -/
theorem minSpectrumNorm_le_norm {M : Matrix n n ℂ} {lam : ℂ} (hlam : lam ∈ spectrum ℂ M) :
    minSpectrumNorm M ≤ ‖lam‖ := by
  rw [minSpectrumNorm_def]
  exact csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z⟩ ⟨lam, hlam, rfl⟩

end SpectralRadiusBase

section SpectralQuantities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex square matrix has finite spectrum. -/
theorem finite_spectrum (M : Matrix n n ℂ) : (spectrum ℂ M).Finite := by
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  refine (M.charpoly.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz

/-- Over `ℂ`, every square matrix on a nonempty finite index type has nonempty spectrum. -/
theorem nonempty_spectrum [Nonempty n] (M : Matrix n n ℂ) : (spectrum ℂ M).Nonempty := by
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Matrix.charpoly_natDegree_eq_dim]
    exact mod_cast Fintype.card_pos.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz⟩

/-- On a nonempty index type, the spectral radius of the identity matrix is `1`. -/
@[simp, grind =]
theorem spectralRadiusReal_one [Nonempty n] : spectralRadiusReal (1 : Matrix n n ℂ) = 1 := by
  simp [spectralRadiusReal_def]

/-- Every eigenvalue `lam ∈ spectrum ℂ M` has modulus at most `spectralRadiusReal M`. -/
theorem norm_le_spectralRadiusReal {M : Matrix n n ℂ} {lam : ℂ} (hlam : lam ∈ spectrum ℂ M) :
    ‖lam‖ ≤ spectralRadiusReal M := by
  have hle : (‖lam‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) lam hlam
  have htr := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (spectralRadius_ne_top M)).mpr hle
  simpa [spectralRadiusReal_def] using htr

/-- On a nonempty index type, `spectralRadiusReal M` is attained at some `lam ∈ spectrum ℂ M`. -/
theorem exists_mem_spectrum_norm_eq_spectralRadiusReal [Nonempty n] (M : Matrix n n ℂ) :
    ∃ lam ∈ spectrum ℂ M, ‖lam‖ = spectralRadiusReal M := by
  obtain ⟨lam, hlam, heq⟩ :=
    spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty (nonempty_spectrum M)
  exact ⟨lam, hlam, by simpa [spectralRadiusReal_def] using congr_arg ENNReal.toReal heq⟩

/-- Upper bound characterization `spectralRadiusReal M ≤ r ↔ ∀ lam ∈ spectrum ℂ M, ‖lam‖ ≤ r`. -/
theorem spectralRadiusReal_le_iff [Nonempty n] {M : Matrix n n ℂ} {r : ℝ} :
    spectralRadiusReal M ≤ r ↔ ∀ lam ∈ spectrum ℂ M, ‖lam‖ ≤ r := by
  refine ⟨fun h lam hlam ↦ (norm_le_spectralRadiusReal hlam).trans h, fun hall ↦ ?_⟩
  obtain ⟨lam, hlam, heq⟩ := exists_mem_spectrum_norm_eq_spectralRadiusReal M
  exact heq ▸ hall lam hlam

/-- Strict upper bound `spectralRadiusReal M < r ↔ ∀ lam ∈ spectrum ℂ M, ‖lam‖ < r`. -/
theorem spectralRadiusReal_lt_iff [Nonempty n] {M : Matrix n n ℂ} {r : ℝ} :
    spectralRadiusReal M < r ↔ ∀ lam ∈ spectrum ℂ M, ‖lam‖ < r := by
  refine ⟨fun h lam hlam ↦ (norm_le_spectralRadiusReal hlam).trans_lt h, fun hall ↦ ?_⟩
  obtain ⟨lam, hlam, heq⟩ := exists_mem_spectrum_norm_eq_spectralRadiusReal M
  exact heq ▸ hall lam hlam

/-- On a nonempty index type, `spectralRadiusReal M < 1 ↔ M.IsComplexSchurStable`. -/
@[simp, grind =]
theorem spectralRadiusReal_lt_one_iff_isComplexSchurStable [Nonempty n] {M : Matrix n n ℂ} :
    spectralRadiusReal M < 1 ↔ M.IsComplexSchurStable := by
  rw [spectralRadiusReal_lt_iff, Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]

/-- When `M` is complex Schur stable, `M.spectralRadiusInOpenUnitDisk = spectralRadiusReal M`. -/
theorem spectralRadiusInOpenUnitDisk_eq_spectralRadiusReal_of_isComplexSchurStable
    {M : Matrix n n ℂ} (hM : M.IsComplexSchurStable) :
    M.spectralRadiusInOpenUnitDisk = spectralRadiusReal M :=
  Matrix.spectralRadiusInOpenUnitDisk_eq_of_isComplexSchurStable
    (Matrix.isComplexSchurStable_iff.mp hM)

/-- On a nonempty index type, `minSpectrumNorm M` is attained at some `lam ∈ spectrum ℂ M`. -/
theorem exists_mem_spectrum_norm_eq_minSpectrumNorm [Nonempty n] (M : Matrix n n ℂ) :
    ∃ lam ∈ spectrum ℂ M, ‖lam‖ = minSpectrumNorm M := by
  let S : Set ℝ := norm '' spectrum ℂ M
  have hfin : S.Finite := (finite_spectrum M).image norm
  have hne : S.Nonempty := (nonempty_spectrum M).image norm
  obtain ⟨lam, hlam, heq⟩ :=
    hfin.isClosed.csInf_mem hne ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z⟩
  exact ⟨lam, hlam, heq.trans (minSpectrumNorm_def M).symm⟩

/-- Lower bound characterization `r ≤ minSpectrumNorm M ↔ ∀ lam ∈ spectrum ℂ M, r ≤ ‖lam‖`. -/
theorem le_minSpectrumNorm_iff [Nonempty n] {M : Matrix n n ℂ} {r : ℝ} :
    r ≤ minSpectrumNorm M ↔ ∀ lam ∈ spectrum ℂ M, r ≤ ‖lam‖ := by
  refine ⟨fun h lam hlam ↦ h.trans (minSpectrumNorm_le_norm hlam), fun hall ↦ ?_⟩
  obtain ⟨lam, hlam, heq⟩ := exists_mem_spectrum_norm_eq_minSpectrumNorm M
  exact heq ▸ hall lam hlam

/-- Strict lower bound `r < minSpectrumNorm M ↔ ∀ lam ∈ spectrum ℂ M, r < ‖lam‖`. -/
theorem lt_minSpectrumNorm_iff [Nonempty n] {M : Matrix n n ℂ} {r : ℝ} :
    r < minSpectrumNorm M ↔ ∀ lam ∈ spectrum ℂ M, r < ‖lam‖ := by
  refine ⟨fun h lam hlam ↦ h.trans_le (minSpectrumNorm_le_norm hlam), fun hall ↦ ?_⟩
  obtain ⟨lam, hlam, heq⟩ := exists_mem_spectrum_norm_eq_minSpectrumNorm M
  exact heq ▸ hall lam hlam

/-- `minSpectrumNorm M ≤ spectralRadiusReal M` for every complex square matrix `M`. -/
theorem minSpectrumNorm_le_spectralRadiusReal (M : Matrix n n ℂ) :
    minSpectrumNorm M ≤ spectralRadiusReal M := by
  classical
  by_cases hne : Nonempty n
  · obtain ⟨lam, hlam, heq⟩ := exists_mem_spectrum_norm_eq_minSpectrumNorm M
    exact heq ▸ norm_le_spectralRadiusReal hlam
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hempty : ¬ (spectrum ℂ M).Nonempty := by
      rintro ⟨lam, hlam⟩
      obtain ⟨v, hv_ne, -⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
      exact hv_ne (Subsingleton.elim v 0)
    have himage : norm '' spectrum ℂ M = ∅ := by
      ext r; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z hz _; exact hempty ⟨z, hz⟩
    rw [minSpectrumNorm_def, himage, Real.sInf_empty]
    exact spectralRadiusReal_nonneg M

/-- Zero does not belong to the spectrum of a nonsingular matrix `M`. -/
theorem zero_notMem_spectrum_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) :
    (0 : ℂ) ∉ spectrum ℂ M := by
  intro h0
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp h0
  rw [zero_smul] at hMv
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hv0 : v = 0 := by
    calc v = (M⁻¹ * M) *ᵥ v := by rw [hinv, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact hv_ne hv0

/-- Nonsingular matrices have nonsingular nonsingular-inverses `IsUnit M⁻¹`. -/
theorem isUnit_nonsing_inv {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit M⁻¹ := by
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  exact (Matrix.isUnit_iff_isUnit_det M⁻¹).mpr (Matrix.isUnit_det_of_right_inverse hmul)

/-- Spectral mapping `lam ∈ spectrum ℂ M⁻¹ ↔ lam⁻¹ ∈ spectrum ℂ M` for nonsingular `M`. -/
theorem mem_spectrum_inv_iff {M : Matrix n n ℂ} (hM : IsUnit M) {lam : ℂ} :
    lam ∈ spectrum ℂ M⁻¹ ↔ lam⁻¹ ∈ spectrum ℂ M := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    rw [inv_zero]
    exact ⟨fun h ↦ (zero_notMem_spectrum_of_isUnit (isUnit_nonsing_inv hM) h).elim,
      fun h ↦ (zero_notMem_spectrum_of_isUnit hM h).elim⟩
  · have hmul1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    have hmul2 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    constructor
    · rintro ⟨v, hv_ne, hinv_v⟩
      have hv_eq : v = lam • (M *ᵥ v) := by
        calc v = (M * M⁻¹) *ᵥ v := by rw [hmul1, Matrix.one_mulVec]
          _ = M *ᵥ (M⁻¹ *ᵥ v) := (Matrix.mulVec_mulVec v M M⁻¹).symm
          _ = lam • (M *ᵥ v) := by rw [hinv_v, Matrix.mulVec_smul]
      refine ⟨v, hv_ne, ?_⟩
      calc M *ᵥ v = (lam⁻¹ * lam) • (M *ᵥ v) := by rw [inv_mul_cancel₀ hlam0, one_smul]
        _ = lam⁻¹ • v := by rw [← smul_smul, ← hv_eq]
    · rintro ⟨v, hv_ne, hMv⟩
      have hv_eq : v = lam⁻¹ • (M⁻¹ *ᵥ v) := by
        calc v = (M⁻¹ * M) *ᵥ v := by rw [hmul2, Matrix.one_mulVec]
          _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
          _ = lam⁻¹ • (M⁻¹ *ᵥ v) := by rw [hMv, Matrix.mulVec_smul]
      refine ⟨v, hv_ne, ?_⟩
      calc M⁻¹ *ᵥ v = (lam * lam⁻¹) • (M⁻¹ *ᵥ v) := by rw [mul_inv_cancel₀ hlam0, one_smul]
        _ = lam • v := by rw [← smul_smul, ← hv_eq]

/-- Spectrum invariance under conjugate transpose: `lam ∈ spectrum ℂ Mᴴ ↔ star lam ∈ spectrum ℂ M`.
-/
theorem mem_spectrum_conjTranspose_iff {M : Matrix n n ℂ} {lam : ℂ} :
    lam ∈ spectrum ℂ Mᴴ ↔ star lam ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det]
  have hconj : (algebraMap ℂ (Matrix n n ℂ) (star lam) - M)ᴴ =
      algebraMap ℂ (Matrix n n ℂ) lam - Mᴴ := by
    rw [Matrix.conjTranspose_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_one]
  rw [← hconj, Matrix.det_conjTranspose, isUnit_iff_ne_zero, isUnit_iff_ne_zero, star_ne_zero]

/-- On a nonempty index type, `0 < minSpectrumNorm M` whenever `IsUnit M`. -/
theorem minSpectrumNorm_pos [Nonempty n] {M : Matrix n n ℂ} (hM : IsUnit M) :
    0 < minSpectrumNorm M := by
  rw [lt_minSpectrumNorm_iff]
  exact fun lam hlam ↦ norm_pos_iff.mpr fun h0 ↦ zero_notMem_spectrum_of_isUnit hM (h0 ▸ hlam)

/-- Reciprocal spectral identity $\rho(M^{-1}) = \mu(M)^{-1}$ for nonsingular `M`. -/
theorem spectralRadiusReal_inv [Nonempty n] {M : Matrix n n ℂ} (hM : IsUnit M) :
    spectralRadiusReal M⁻¹ = (minSpectrumNorm M)⁻¹ := by
  have hμ_pos : 0 < minSpectrumNorm M := minSpectrumNorm_pos hM
  refine le_antisymm (spectralRadiusReal_le_iff.mpr fun z hz ↦ ?_) ?_
  · have hz0 : z ≠ 0 := fun h0 ↦
      zero_notMem_spectrum_of_isUnit (isUnit_nonsing_inv hM) (h0 ▸ hz)
    have hle : minSpectrumNorm M ≤ ‖z‖⁻¹ := by
      simpa only [norm_inv] using minSpectrumNorm_le_norm ((mem_spectrum_inv_iff hM).mp hz)
    exact (le_inv_comm₀ hμ_pos (norm_pos_iff.mpr hz0)).mp hle
  · obtain ⟨lam, hlam, heq⟩ := exists_mem_spectrum_norm_eq_minSpectrumNorm M
    have hlam_inv : lam⁻¹ ∈ spectrum ℂ M⁻¹ :=
      (mem_spectrum_inv_iff hM).mpr (by simpa only [inv_inv] using hlam)
    calc (minSpectrumNorm M)⁻¹ = ‖lam⁻¹‖ := by rw [← heq, norm_inv]
      _ ≤ spectralRadiusReal M⁻¹ := norm_le_spectralRadiusReal hlam_inv

/-- Antistability characterization $1 < \mu(M) \iff M^{-1}$ is Schur stable. -/
theorem one_lt_minSpectrumNorm_iff_isComplexSchurStable_inv [Nonempty n]
    {M : Matrix n n ℂ} (hM : IsUnit M) :
    1 < minSpectrumNorm M ↔ M⁻¹.IsComplexSchurStable := by
  rw [← spectralRadiusReal_lt_one_iff_isComplexSchurStable, spectralRadiusReal_inv hM,
    inv_lt_one₀ (minSpectrumNorm_pos hM)]

/-- Almost-antistability characterization $1 \le \mu(M) \iff \rho(M^{-1}) \le 1$. -/
theorem one_le_minSpectrumNorm_iff_spectralRadiusReal_inv_le_one [Nonempty n]
    {M : Matrix n n ℂ} (hM : IsUnit M) :
    1 ≤ minSpectrumNorm M ↔ spectralRadiusReal M⁻¹ ≤ 1 := by
  rw [spectralRadiusReal_inv hM, inv_le_one₀ (minSpectrumNorm_pos hM)]

end SpectralQuantities

/-! ### 2. R-linear and order-`r` R-superlinear matrix convergence -/

section MatrixRootConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Root-convergence factor $\limsup_{k \to \infty} \|X_k - X_*\|^{1/k}$ in `ℝ≥0∞`
(`\label{def-Rconv}`(a)). -/
noncomputable def matrixRootFactor (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (‖X k - Xstar‖ ^ (1 / (k : ℝ)))) atTop

/-- Definitional unfolding of `matrixRootFactor`. -/
theorem matrixRootFactor_def (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) :
    matrixRootFactor X Xstar =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (‖X k - Xstar‖ ^ (1 / (k : ℝ)))) atTop := by rfl

/-- `matrixRootFactor` coincides with `Optimization.rootConvergenceFactor`. -/
@[simp, grind =]
theorem matrixRootFactor_eq_rootConvergenceFactor (X : ℕ → Matrix n n ℂ)
    (Xstar : Matrix n n ℂ) :
    matrixRootFactor X Xstar = Optimization.rootConvergenceFactor X Xstar := by
  simp only [matrixRootFactor_def, Optimization.rootConvergenceFactor_def, dist_eq_norm]

/-- At-least R-linear matrix convergence (`\label{def-Rconv}`(a)). -/
def ConvergesAtLeastRLinearlyTo (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) : Prop :=
  ∃ σ ∈ Set.Ioo (0 : ℝ) 1, matrixRootFactor X Xstar ≤ ENNReal.ofReal σ

/-- Definitional unfolding of `ConvergesAtLeastRLinearlyTo`. -/
theorem convergesAtLeastRLinearlyTo_def (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) :
    ConvergesAtLeastRLinearlyTo X Xstar =
      (∃ σ ∈ Set.Ioo (0 : ℝ) 1, matrixRootFactor X Xstar ≤ ENNReal.ofReal σ) := by rfl

/-- Simplification characterization of `ConvergesAtLeastRLinearlyTo`. -/
@[simp, grind =]
theorem convergesAtLeastRLinearlyTo_iff {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} :
    ConvergesAtLeastRLinearlyTo X Xstar ↔
      ∃ σ ∈ Set.Ioo (0 : ℝ) 1, matrixRootFactor X Xstar ≤ ENNReal.ofReal σ := by rfl

/-- `ConvergesAtLeastRLinearlyTo X Xstar ↔ matrixRootFactor X Xstar < 1`. -/
theorem convergesAtLeastRLinearlyTo_iff_rootFactor_lt_one
    {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} :
    ConvergesAtLeastRLinearlyTo X Xstar ↔ matrixRootFactor X Xstar < 1 := by
  rw [convergesAtLeastRLinearlyTo_iff]
  constructor
  · rintro ⟨σ, ⟨_, hσ1⟩, hle⟩
    refine lt_of_le_of_lt hle ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hσ1
  · intro hlt
    have htop : matrixRootFactor X Xstar ≠ ⊤ := ne_top_of_lt hlt
    let ρ : ℝ := (matrixRootFactor X Xstar).toReal
    have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
    have hρ1 : ρ < 1 := by
      simpa [ρ] using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt
    refine ⟨(ρ + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by dsimp [ρ]; linarith)

/-- Equivalence with `Optimization.ConvergesRLinearlyTo`. -/
theorem convergesAtLeastRLinearlyTo_iff_convergesRLinearlyTo
    {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} :
    ConvergesAtLeastRLinearlyTo X Xstar ↔ Optimization.ConvergesRLinearlyTo X Xstar := by
  rw [convergesAtLeastRLinearlyTo_iff_rootFactor_lt_one, matrixRootFactor_eq_rootConvergenceFactor,
    Optimization.convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one]

/-- Every at-least R-linearly convergent matrix sequence converges to `Xstar`. -/
theorem ConvergesAtLeastRLinearlyTo.tendsto {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (h : ConvergesAtLeastRLinearlyTo X Xstar) : Tendsto X atTop (𝓝 Xstar) :=
  (convergesAtLeastRLinearlyTo_iff_convergesRLinearlyTo.mp h).tendsto

/-- Negation invariance `matrixRootFactor (fun k ↦ -X k) (-Xstar) = matrixRootFactor X Xstar`. -/
theorem matrixRootFactor_neg (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) :
    matrixRootFactor (fun k ↦ -X k) (-Xstar) = matrixRootFactor X Xstar := by
  simp only [matrixRootFactor_def]
  congr 1; ext k
  rw [show -X k - -Xstar = -(X k - Xstar) by abel, norm_neg]

/-- Eventual geometric bound `‖X k - Xstar‖ ≤ C * ρ ^ k` (`0 ≤ ρ`) bounds `matrixRootFactor`. -/
theorem matrixRootFactor_le_of_eventually_norm_sub_le
    {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} {C ρ : ℝ}
    (hρ : 0 ≤ ρ) (hle : ∀ᶠ k in atTop, ‖X k - Xstar‖ ≤ C * ρ ^ k) :
    matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ := by
  rw [matrixRootFactor_eq_rootConvergenceFactor]
  exact Optimization.rootConvergenceFactor_le_of_eventually_le_mul_pow hρ
    (hle.mono fun _ hk ↦ by simpa only [dist_eq_norm] using hk)

/-- Global geometric bound `∀ k, ‖X k - Xstar‖ ≤ C * ρ ^ k` (`0 ≤ ρ`) bounds `matrixRootFactor`. -/
theorem matrixRootFactor_le_of_norm_sub_le
    {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} {C ρ : ℝ}
    (hρ : 0 ≤ ρ) (hle : ∀ k, ‖X k - Xstar‖ ≤ C * ρ ^ k) :
    matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ :=
  matrixRootFactor_le_of_eventually_norm_sub_le hρ (Eventually.of_forall hle)

/-- `0 ≤ ρ < 1` and `matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ` imply R-linear convergence. -/
theorem convergesAtLeastRLinearlyTo_of_matrixRootFactor_le
    {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hle : matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ) :
    ConvergesAtLeastRLinearlyTo X Xstar :=
  ⟨(ρ + 1) / 2, ⟨by linarith, by linarith⟩, hle.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- Global geometric bound `∀ k, ‖X k - Xstar‖ ≤ C * ρ ^ k` (`0 ≤ ρ < 1`) gives R-linear rate. -/
theorem convergesAtLeastRLinearlyTo_of_norm_sub_le
    {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hle : ∀ k, ‖X k - Xstar‖ ≤ C * ρ ^ k) :
    ConvergesAtLeastRLinearlyTo X Xstar :=
  convergesAtLeastRLinearlyTo_of_matrixRootFactor_le hρ0 hρ1
    (matrixRootFactor_le_of_norm_sub_le hρ0 hle)

/-- Order-`r` root-convergence factor $\limsup_{k \to \infty} \|X_k - X_*\|^{1 / r^k}$
(`\label{def-Rconv}`(b)). -/
noncomputable def matrixOrderRootFactor (r : ℝ) (X : ℕ → Matrix n n ℂ)
    (Xstar : Matrix n n ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (‖X k - Xstar‖ ^ (1 / r ^ k))) atTop

/-- Definitional unfolding of `matrixOrderRootFactor`. -/
theorem matrixOrderRootFactor_def (r : ℝ) (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) :
    matrixOrderRootFactor r X Xstar =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (‖X k - Xstar‖ ^ (1 / r ^ k))) atTop := by rfl

/-- Negation invariance `matrixOrderRootFactor r (-X) (-Xstar) = matrixOrderRootFactor r X Xstar`.
-/
@[simp]
theorem matrixOrderRootFactor_neg (r : ℝ) (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) :
    matrixOrderRootFactor r (fun k ↦ -X k) (-Xstar) = matrixOrderRootFactor r X Xstar := by
  simp only [matrixOrderRootFactor_def]
  congr 1; ext k
  rw [show -X k - -Xstar = -(X k - Xstar) by abel, norm_neg]

/-- At-least R-superlinear convergence of order $r > 1$ (`\label{def-Rconv}`(b)). -/
def ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (X : ℕ → Matrix n n ℂ)
    (Xstar : Matrix n n ℂ) : Prop :=
  1 < r ∧ ∃ σ ∈ Set.Ioo (0 : ℝ) 1, matrixOrderRootFactor r X Xstar ≤ ENNReal.ofReal σ

/-- Definitional unfolding of `ConvergesAtLeastRSuperlinearlyOrderTo`. -/
theorem convergesAtLeastRSuperlinearlyOrderTo_def (r : ℝ) (X : ℕ → Matrix n n ℂ)
    (Xstar : Matrix n n ℂ) :
    ConvergesAtLeastRSuperlinearlyOrderTo r X Xstar =
      (1 < r ∧ ∃ σ ∈ Set.Ioo (0 : ℝ) 1, matrixOrderRootFactor r X Xstar ≤ ENNReal.ofReal σ) := by
  rfl

/-- Simplification characterization of `ConvergesAtLeastRSuperlinearlyOrderTo`. -/
@[simp, grind =]
theorem convergesAtLeastRSuperlinearlyOrderTo_iff {r : ℝ} {X : ℕ → Matrix n n ℂ}
    {Xstar : Matrix n n ℂ} :
    ConvergesAtLeastRSuperlinearlyOrderTo r X Xstar ↔
      1 < r ∧ ∃ σ ∈ Set.Ioo (0 : ℝ) 1, matrixOrderRootFactor r X Xstar ≤ ENNReal.ofReal σ := by
  rfl

/-- `1 < r`, `0 ≤ ρ < 1`, and `matrixOrderRootFactor r X Xstar ≤ ENNReal.ofReal ρ` imply order-`r`
R-superlinear convergence. -/
theorem convergesAtLeastRSuperlinearlyOrderTo_of_le
    {r ρ : ℝ} {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (hr : 1 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hle : matrixOrderRootFactor r X Xstar ≤ ENNReal.ofReal ρ) :
    ConvergesAtLeastRSuperlinearlyOrderTo r X Xstar :=
  ⟨hr, (ρ + 1) / 2, ⟨by linarith, by linarith⟩,
    hle.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- Order-`r` R-superlinear convergence implies `Tendsto X atTop (𝓝 Xstar)`. -/
theorem ConvergesAtLeastRSuperlinearlyOrderTo.tendsto
    {r : ℝ} {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (h : ConvergesAtLeastRSuperlinearlyOrderTo r X Xstar) :
    Tendsto X atTop (𝓝 Xstar) := by
  obtain ⟨hr, σ, ⟨hσ0, hσ1⟩, hle⟩ := h
  let μ : ℝ := (σ + 1) / 2
  have hμ0 : 0 < μ := by dsimp [μ]; linarith
  have hμ1 : μ < 1 := by dsimp [μ]; linarith
  have hlt : matrixOrderRootFactor r X Xstar < ENNReal.ofReal μ :=
    lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hμ0).mpr (by dsimp [μ]; linarith))
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hev : ∀ᶠ k in atTop, ‖X k - Xstar‖ ≤ Real.exp (Real.log μ * r ^ k) := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with k hk
    have hk_real : ‖X k - Xstar‖ ^ (1 / r ^ k) < μ :=
      (ENNReal.ofReal_lt_ofReal_iff hμ0).mp hk
    have hrk : 0 < r ^ k := pow_pos hr0 k
    have hpow_eq : (‖X k - Xstar‖ ^ (1 / r ^ k)) ^ (r ^ k) = ‖X k - Xstar‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hrk.ne', Real.rpow_one]
    calc ‖X k - Xstar‖ = (‖X k - Xstar‖ ^ (1 / r ^ k)) ^ (r ^ k) := hpow_eq.symm
      _ ≤ μ ^ (r ^ k) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk_real.le hrk.le
      _ = Real.exp (Real.log μ * r ^ k) := Real.rpow_def_of_pos hμ0 (r ^ k)
  have hbot : Tendsto (fun k : ℕ ↦ Real.log μ * r ^ k) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (Real.log_neg hμ0 hμ1) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hnorm0 : Tendsto (fun k : ℕ ↦ ‖X k - Xstar‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev
      (Real.tendsto_exp_atBot.comp hbot)
  rwa [← tendsto_iff_norm_sub_tendsto_zero] at hnorm0

/-- Subsequence rate transfer `matrixOrderRootFactor r (X ∘ (r ^ ·)) Xstar ≤ matrixRootFactor`. -/
theorem matrixOrderRootFactor_pow_le_matrixRootFactor
    {r : ℕ} (hr : 1 < r) (X : ℕ → Matrix n n ℂ) (Xstar : Matrix n n ℂ) :
    matrixOrderRootFactor (r : ℝ) (fun k ↦ X (r ^ k)) Xstar ≤ matrixRootFactor X Xstar := by
  have hφ : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  let u : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (‖X m - Xstar‖ ^ (1 / (m : ℝ)))
  have heq : (fun k : ℕ ↦ ENNReal.ofReal (‖X (r ^ k) - Xstar‖ ^ (1 / (r : ℝ) ^ k))) =
      u ∘ (fun k : ℕ ↦ r ^ k) := by ext k; simp [u, Nat.cast_pow]
  rw [matrixOrderRootFactor_def, matrixRootFactor_def, heq, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hφ.eventually ha

/-- Bound on `matrixOrderRootFactor` for `fun k ↦ X (r ^ k)` (even if `X 0` differs). -/
theorem matrixOrderRootFactor_eventually_pow_le
    {r : ℕ} {ρ : ℝ} {X Y : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (hr : 1 < r) (hev : ∀ᶠ k in atTop, Y k = X (r ^ k))
    (hle : matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ) :
    matrixOrderRootFactor (r : ℝ) Y Xstar ≤ ENNReal.ofReal ρ := by
  have heq : matrixOrderRootFactor (r : ℝ) Y Xstar =
      matrixOrderRootFactor (r : ℝ) (fun k ↦ X (r ^ k)) Xstar := by
    rw [matrixOrderRootFactor_def, matrixOrderRootFactor_def]
    exact Filter.limsup_congr (hev.mono fun k hk ↦ by rw [hk])
  exact heq.trans_le ((matrixOrderRootFactor_pow_le_matrixRootFactor hr X Xstar).trans hle)

/-- Bound on `matrixOrderRootFactor` for `fun k ↦ X (r ^ k)`. -/
theorem matrixOrderRootFactor_pow_le
    {r : ℕ} {ρ : ℝ} {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (hr : 1 < r) (hle : matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ) :
    matrixOrderRootFactor (r : ℝ) (fun k ↦ X (r ^ k)) Xstar ≤ ENNReal.ofReal ρ :=
  (matrixOrderRootFactor_pow_le_matrixRootFactor hr X Xstar).trans hle

/-- Shifted exponential-subsequence rate transfer for `fun k ↦ X (r ^ k - 1)`. -/
theorem matrixOrderRootFactor_pow_sub_one_le
    {r : ℕ} {ρ : ℝ} {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (hr : 1 < r) (hρ : 0 ≤ ρ) (hle : matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ) :
    matrixOrderRootFactor (r : ℝ) (fun k ↦ X (r ^ k - 1)) Xstar ≤ ENNReal.ofReal ρ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let q : ℝ := ρ + (ε : ℝ)
  have hq_pos : 0 < q := add_pos_of_nonneg_of_pos hρ hε_pos
  have hlt_q : Optimization.rootConvergenceFactor X Xstar < ENNReal.ofReal q := by
    rw [← matrixRootFactor_eq_rootConvergenceFactor]
    exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (by dsimp [q]; linarith))
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Optimization.eventually_dist_le_pow_of_rootConvergenceFactor_lt hlt_q)
  have hr_real : (1 : ℝ) < (r : ℝ) := mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hr_real
  have hφ : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / (r : ℝ) ^ k) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hr_real)).congr
      fun k ↦ (one_div ((r : ℝ) ^ k)).symm
  have hqinv_cont : ContinuousAt (fun t : ℝ ↦ (q⁻¹) ^ t) 0 :=
    Real.continuousAt_const_rpow (inv_ne_zero hq_pos.ne')
  have hlim_real : Tendsto (fun k : ℕ ↦ (q⁻¹) ^ (1 / (r : ℝ) ^ k) * q) atTop (𝓝 q) := by
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul] using
      (hqinv_cont.tendsto.comp hinv_zero).mul_const q
  have hlim_enn :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((q⁻¹) ^ (1 / (r : ℝ) ^ k) * q)) atTop
        (𝓝 (ENNReal.ofReal q)) :=
    (ENNReal.continuous_ofReal.tendsto q).comp hlim_real
  have hbound :
      matrixOrderRootFactor (r : ℝ) (fun k ↦ X (r ^ k - 1)) Xstar ≤ ENNReal.ofReal q := by
    rw [← hlim_enn.limsup_eq, matrixOrderRootFactor_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hφ.eventually (eventually_ge_atTop (N + 1))] with k hkr
    have hrk1 : 1 ≤ r ^ k := by omega
    have hdist := hN (r ^ k - 1) (by omega)
    rw [dist_eq_norm] at hdist
    have hqpow : q ^ (r ^ k - 1) = q⁻¹ * q ^ (r ^ k) := by
      have h1 : q * q ^ (r ^ k - 1) = q ^ (r ^ k) := by
        rw [← pow_succ', Nat.sub_add_cancel hrk1]
      rw [← h1, inv_mul_cancel_left₀ hq_pos.ne']
    have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := pow_pos hr_pos k
    have hq_rpow : (q ^ (r ^ k)) ^ (1 / (r : ℝ) ^ k) = q := by
      rw [← Real.rpow_natCast, Nat.cast_pow, ← Real.rpow_mul hq_pos.le,
        mul_one_div_cancel hrk_pos.ne', Real.rpow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖X (r ^ k - 1) - Xstar‖ ^ (1 / (r : ℝ) ^ k)
        ≤ (q ^ (r ^ k - 1)) ^ (1 / (r : ℝ) ^ k) :=
          Real.rpow_le_rpow (norm_nonneg _) hdist (by positivity)
      _ = (q⁻¹) ^ (1 / (r : ℝ) ^ k) * (q ^ (r ^ k)) ^ (1 / (r : ℝ) ^ k) := by
          rw [hqpow, Real.mul_rpow (inv_nonneg.mpr hq_pos.le) (pow_nonneg hq_pos.le _)]
      _ = (q⁻¹) ^ (1 / (r : ℝ) ^ k) * q := by rw [hq_rpow]
  simpa only [q, ENNReal.ofReal_add hρ hε_pos.le, ENNReal.ofReal_coe_nnreal] using hbound

/-- Order-`r` R-superlinear convergence of `fun k ↦ X (r ^ k)` from `matrixRootFactor` bound. -/
theorem convergesAtLeastRSuperlinearlyOrderTo_pow_of_matrixRootFactor_le
    {r : ℕ} {ρ : ℝ} {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (hr : 1 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hle : matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ) :
    ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ X (r ^ k)) Xstar :=
  convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr) hρ0 hρ1
    (matrixOrderRootFactor_pow_le hr hle)

/-- Order-`r` R-superlinear convergence of `fun k ↦ X (r ^ k - 1)` from `matrixRootFactor` bound. -/
theorem convergesAtLeastRSuperlinearlyOrderTo_pow_sub_one_of_matrixRootFactor_le
    {r : ℕ} {ρ : ℝ} {X : ℕ → Matrix n n ℂ} {Xstar : Matrix n n ℂ}
    (hr : 1 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hle : matrixRootFactor X Xstar ≤ ENNReal.ofReal ρ) :
    ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ X (r ^ k - 1)) Xstar :=
  convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr) hρ0 hρ1
    (matrixOrderRootFactor_pow_sub_one_le hr hρ0 hle)

end MatrixRootConvergence

end Papers.arxiv_2111_08923
