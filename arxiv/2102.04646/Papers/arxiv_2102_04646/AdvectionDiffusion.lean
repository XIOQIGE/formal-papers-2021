module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2102_04646.OneStep

/-!
# Motivating PDE Spatial Operators, Advection–Diffusion Spectrum, and SDIRK Schemes

Formalization of the motivating ODE spatial operators (Section 1) and the periodic 1D
advection–diffusion test problem with two-stage SDIRK integrators (Section 2) of
`arXiv:2102.04646` (`2021-02-08` source):

1. **Spatial operator classes** (``–``):
   - `diffusion_isRightHalfPlaneSpectrum`: Hermitian positive semidefinite diffusion matrices have
     `σ(L) ⊆ ℝ⁺ ⊆ ℂ⁺`.
   - `schrodinger_isRightHalfPlaneSpectrum`: Schrödinger operators `i • L` with `σ(L) ⊆ ℝ⁺` satisfy
     `σ(i • L) ⊆ i ℝ⁺ ⊆ ℂ⁺`.
   - `acousticWaveBlock`, `acousticWaveMatrix`, `mem_spectrum_acousticWaveBlock_iff`,
     `acousticWaveMatrix_isRightHalfPlaneSpectrum`, `acousticWaveMatrix_diagonalization`:
     first-order acoustic wave reduction `[[0, -I], [L, 0]]` satisfies `σ(A) ⊆ i ℝ ⊆ ℂ⁺`
     (with explicit `Fin (m + m)` diagonalization when `L` has positive real spectrum, and
     explicit `-i ∈ σ(A)` witness illustrating `σ(A) ⊆ i ℝ` vs `i ℝ⁺`).
2. **Periodic 1D centered-difference advection–diffusion matrix** (``–``):
   - `advectionDiffusionRow`, `advectionDiffusionMatrix`, `advectionDiffusionEigenvalue`,
     `advectionDiffusionMatrix_diagonalization`,
     `isRightHalfPlaneSpectrum_advectionDiffusionMatrix`:
     unitary DFT diagonalization by `Matrix.posDFTMatrix N_x` with eigenvalues
     `2 ν N_x² (1 - cos(2π k / N_x)) - i N_x sin(2π k / N_x)`.
3. **Two-stage SDIRK family and stability analysis** (``–``):
   - `sdirk2Tableau`, `sdirk2Tableau_isOrderTwo`, `sdirk2Tableau_stabilityFunction`,
     `sdirk2_norm_diff_sq_identity`, `sdirk2Tableau_isAStable_iff` (`IsAStable ↔ 1 / 4 ≤ γ`).
   - `sdirk2CondTableau` (`γ = 1/5`, order 2, not `A`-stable; stable at `N_x = 100, Δt = 0.02,
     ν = 10⁻³`, unstable at `ν = 2 × 10⁻⁴` via mode `k = 25`), `sdirk3UncondTableau`
     (`γ = (3 + √3) / 6`, order 3, `A`-stable), and their PinT convergence applications.

## Main declarations

- `Papers.arxiv_2102_04646.diffusion_isRightHalfPlaneSpectrum`,
  `Papers.arxiv_2102_04646.schrodinger_isRightHalfPlaneSpectrum`,
  `Papers.arxiv_2102_04646.acousticWaveBlock`,
  `Papers.arxiv_2102_04646.acousticWaveMatrix`,
  `Papers.arxiv_2102_04646.mem_spectrum_acousticWaveBlock_iff`,
  `Papers.arxiv_2102_04646.acousticWaveMatrix_isRightHalfPlaneSpectrum`,
  `Papers.arxiv_2102_04646.acousticWaveMatrix_diagonalization`.
- `Papers.arxiv_2102_04646.advectionDiffusionRow`,
  `Papers.arxiv_2102_04646.advectionDiffusionMatrix`,
  `Papers.arxiv_2102_04646.advectionDiffusionEigenvalue`,
  `Papers.arxiv_2102_04646.advectionDiffusionMatrix_diagonalization`,
  `Papers.arxiv_2102_04646.isRightHalfPlaneSpectrum_advectionDiffusionMatrix`.
- `Papers.arxiv_2102_04646.sdirk2Tableau`,
  `Papers.arxiv_2102_04646.sdirk2Tableau_isOrderTwo`,
  `Papers.arxiv_2102_04646.sdirk2Tableau_stabilityFunction`,
  `Papers.arxiv_2102_04646.sdirk2Tableau_isAStable_iff`,
  `Papers.arxiv_2102_04646.sdirk2CondTableau`,
  `Papers.arxiv_2102_04646.not_sdirk2CondTableau_isAStable`,
  `Papers.arxiv_2102_04646.sdirk2CondTableau_stable_advectionDiffusion_100`,
  `Papers.arxiv_2102_04646.sdirk2CondTableau_unstable_advectionDiffusion_100`,
  `Papers.arxiv_2102_04646.sdirk3UncondTableau`,
  `Papers.arxiv_2102_04646.sdirk3UncondTableau_isOrderThree`,
  `Papers.arxiv_2102_04646.sdirk3UncondTableau_isAStable`,
  `Papers.arxiv_2102_04646.sdirk3UncondTableau_advectionDiffusion_convergence`.

## Source correspondence

- `manuscript.tex`:
  - Section 1 (lines 115–125, ``): `diffusion_isRightHalfPlaneSpectrum`,
    `schrodinger_isRightHalfPlaneSpectrum`, `acousticWaveBlock`, `acousticWaveMatrix`,
    `acousticWaveMatrix_isRightHalfPlaneSpectrum`, `acousticWaveMatrix_diagonalization`.
  - Section 2 (``–``): `advectionDiffusionMatrix`,
    `advectionDiffusionMatrix_diagonalization`, `sdirk2Tableau`, `sdirk2Tableau_isAStable_iff`,
    `sdirk2CondTableau`, `sdirk3UncondTableau`, and the `N_x = 100`, `Δt = 0.02`,
    `ν ∈ {10⁻³, 2 × 10⁻⁴}` stability and convergence results.

## Formalization Notes

- Section 1 (line 123) writes `σ(A) ⊆ i ℝ⁺` for the first-order acoustic wave matrix
  ``; whenever `L = -Δ_h` has a positive eigenvalue `μ > 0`, `-i √μ ∈ σ(A)` has
  negative imaginary part, so `σ(A) ⊆ i ℝ ⊆ ℂ⁺` (`acousticWaveBlock_neg_imag_eigenvalue_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix Kronecker Matrix.Norms.Operator ComplexOrder

/-! ### Section 1: Diffusion, Schrödinger, and acoustic wave operators -/

section PDEOperators

/-- A positive semidefinite complex Hermitian matrix `L` (e.g. a discrete Laplacian `-Δ_h`) has
nonnegative real spectrum `σ(L) ⊆ ℝ⁺`, and hence `IsRightHalfPlaneSpectrum L`. -/
theorem diffusion_isRightHalfPlaneSpectrum {m : ℕ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hL : L.PosSemidef) :
    (∀ μ ∈ spectrum ℂ L, μ.im = 0 ∧ 0 ≤ μ.re) ∧ IsRightHalfPlaneSpectrum L := by
  let U := (hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hUU : U * Uᴴ = 1 := by
    change (hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
      star (hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1
    exact Unitary.coe_mul_star_self hL.isHermitian.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    change star (hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
      (hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1
    exact Unitary.coe_star_mul_self hL.isHermitian.eigenvectorUnitary
  have hUunit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hUU'⟩, rfl⟩
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU
  have hdiag : L = U * Matrix.diagonal (fun j ↦ (hL.isHermitian.eigenvalues j : ℂ)) * U⁻¹ := by
    rw [hUinv]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hL.isHermitian.spectral_theorem
  have hspec : ∀ μ ∈ spectrum ℂ L, μ.im = 0 ∧ 0 ≤ μ.re := fun μ hμ ↦ by
    obtain ⟨j, rfl⟩ := (mem_spectrum_iff_of_diagonalized hUunit hdiag).mp hμ
    exact ⟨Complex.ofReal_im _, hL.eigenvalues_nonneg j⟩
  exact ⟨hspec, fun μ hμ ↦ (hspec μ hμ).2⟩

/-- Scaling a nonnegative-real-spectrum operator `L` (`σ(L) ⊆ ℝ⁺`) by `i` produces a
Schrödinger operator `i • L` with `σ(i • L) ⊆ i ℝ⁺ ⊆ ℂ⁺`. -/
theorem schrodinger_isRightHalfPlaneSpectrum {m : ℕ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hL : ∀ μ ∈ spectrum ℂ L, μ.im = 0 ∧ 0 ≤ μ.re) :
    (∀ lam ∈ spectrum ℂ (Complex.I • L), lam.re = 0 ∧ 0 ≤ lam.im) ∧
      IsRightHalfPlaneSpectrum (Complex.I • L) := by
  let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hmem : ∀ lam : ℂ, lam ∈ spectrum ℂ (Complex.I • L) ↔ (-Complex.I * lam) ∈ spectrum ℂ L := by
    intro lam
    have heq := spectrum.smul_mem_smul_iff (a := L) (s := -Complex.I * lam) (r := uI)
    have hr1 : uI • (-Complex.I * lam) = lam := by
      change Complex.I * (-Complex.I * lam) = lam
      calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
        _ = lam := by rw [Complex.I_mul_I]; ring
    have hr2 : uI • L = Complex.I • L := rfl
    rwa [hr1, hr2] at heq
  have hspec : ∀ lam ∈ spectrum ℂ (Complex.I • L), lam.re = 0 ∧ 0 ≤ lam.im := fun lam hlam ↦ by
    obtain ⟨him, hre⟩ := hL (-Complex.I * lam) ((hmem lam).mp hlam)
    simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at him hre
    exact ⟨by linarith, by linarith⟩
  exact ⟨hspec, fun lam hlam ↦ (hspec lam hlam).1.ge⟩

/-- Block first-order acoustic wave matrix `[[0, -I_m], [L, 0]]`. -/
def acousticWaveBlock {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 (-1) L 0

/-- Definitional unfolding of `acousticWaveBlock`. -/
lemma acousticWaveBlock_def {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) :
    acousticWaveBlock L = Matrix.fromBlocks 0 (-1) L 0 := rfl

@[simp, grind =] lemma acousticWaveBlock_inl_inl {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : acousticWaveBlock L (Sum.inl i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma acousticWaveBlock_inl_inr {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    acousticWaveBlock L (Sum.inl i) (Sum.inr j) = -(1 : Matrix (Fin m) (Fin m) ℂ) i j := rfl
@[simp, grind =] lemma acousticWaveBlock_inr_inl {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : acousticWaveBlock L (Sum.inr i) (Sum.inl j) = L i j := rfl
@[simp, grind =] lemma acousticWaveBlock_inr_inr {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : acousticWaveBlock L (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `Fin (m + m)`-indexed first-order acoustic wave matrix `[[0, -I_m], [L, 0]]`. -/
def acousticWaveMatrix {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℂ :=
  (acousticWaveBlock L).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `acousticWaveMatrix`. -/
lemma acousticWaveMatrix_def {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) :
    acousticWaveMatrix L =
      (acousticWaveBlock L).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Exact spectral characterization of `acousticWaveBlock L`: `lam ∈ σ(A) ↔ -lam^2 ∈ σ(L)`. -/
theorem mem_spectrum_acousticWaveBlock_iff {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ (acousticWaveBlock L) ↔ -(lam ^ 2) ∈ spectrum ℂ L := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, acousticWaveBlock_def]
  have hM : lam • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) - Matrix.fromBlocks 0 (-1) L 0 =
      Matrix.fromBlocks (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) 1 (-L) (lam • 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 (-(lam • 1)) 1
  have hUdet : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 1 0
  have hS_sq : S * S = 1 := by
    dsimp only [S]
    rw [Matrix.fromBlocks_multiply]
    simp [← Matrix.fromBlocks_one]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp ⟨⟨S, S, hS_sq, hS_sq⟩, rfl⟩
  have hprod : Matrix.fromBlocks (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) 1 (-L) (lam • 1) * U =
      S * Matrix.fromBlocks (-(lam ^ 2 • 1 + L)) (lam • 1) 0 1 := by
    dsimp only [U, S]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, pow_two, add_comm]
  rw [hM, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hdet_eq : (Matrix.fromBlocks (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) 1 (-L) (lam • 1)).det =
      S.det * (-(lam ^ 2) • (1 : Matrix (Fin m) (Fin m) ℂ) - L).det := by
    calc (Matrix.fromBlocks (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) 1 (-L) (lam • 1)).det
        = (Matrix.fromBlocks (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) 1 (-L) (lam • 1) * U).det := by
            rw [Matrix.det_mul, hUdet, mul_one]
      _ = (S * Matrix.fromBlocks (-(lam ^ 2 • 1 + L)) (lam • 1) 0 1).det := by rw [hprod]
      _ = S.det * (-(lam ^ 2) • (1 : Matrix (Fin m) (Fin m) ℂ) - L).det := by
            rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
              show -(lam ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) + L) = -(lam ^ 2) • 1 - L by
                rw [neg_smul]; abel]
  rw [hdet_eq, not_congr ((IsUnit.mul_iff).trans (and_iff_right hSdet))]

/-- Conjugation by `finSumFinEquiv` preserves `spectrum ℂ` and `acousticWaveMatrix L` inherits the
purely imaginary right-half-plane spectrum property whenever `σ(L) ⊆ ℝ⁺`. -/
theorem acousticWaveMatrix_isRightHalfPlaneSpectrum {m : ℕ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hL : ∀ μ ∈ spectrum ℂ L, μ.im = 0 ∧ 0 ≤ μ.re) :
    (∀ lam ∈ spectrum ℂ (acousticWaveMatrix L), lam.re = 0) ∧
      IsRightHalfPlaneSpectrum (acousticWaveMatrix L) := by
  have hL_spec : ∀ lam : ℂ, lam ∈ spectrum ℂ (acousticWaveMatrix L) ↔
      lam ∈ spectrum ℂ (acousticWaveBlock L) := by
    intro lam
    let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))
    have hconj : acousticWaveMatrix L = e (acousticWaveBlock L) := rfl
    rw [hconj, AlgEquiv.spectrum_eq]
  have hspec : ∀ lam ∈ spectrum ℂ (acousticWaveMatrix L), lam.re = 0 := fun lam hlam ↦ by
    have hneg := (mem_spectrum_acousticWaveBlock_iff L lam).mp ((hL_spec lam).mp hlam)
    obtain ⟨him, hre⟩ := hL (-(lam ^ 2)) hneg
    have hsq_im : (lam * lam).im = 0 := by
      rw [← pow_two]; simpa using neg_eq_zero.mp (by simpa using him)
    have hsq_re : (lam * lam).re ≤ 0 := by
      rw [← pow_two]; simpa using neg_nonneg.mp (by simpa using hre)
    rw [Complex.mul_im] at hsq_im
    rw [Complex.mul_re] at hsq_re
    have hri : lam.re * lam.im = 0 := by linarith
    rcases mul_eq_zero.mp hri with hr | hi
    · exact hr
    · rw [hi, mul_zero, sub_zero] at hsq_re
      nlinarith [mul_self_nonneg lam.re]
  exact ⟨hspec, fun lam hlam ↦ (hspec lam hlam).ge⟩

/-- Explicit `Fin (m + m)` diagonalization of `acousticWaveMatrix L` when `L = Q * diagonal μ * Q⁻¹`
has strictly positive real eigenvalues `μ j = (r j : ℂ)` with `0 < r j`. -/
theorem acousticWaveMatrix_diagonalization {m : ℕ} {L Q : Matrix (Fin m) (Fin m) ℂ}
    {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j) (hQ : IsUnit Q)
    (hL : L = Q * Matrix.diagonal (fun j ↦ (r j : ℂ)) * Q⁻¹) :
    ∃ (P : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) (eig : Fin (m + m) → ℂ),
      IsUnit P ∧
        acousticWaveMatrix L = P * Matrix.diagonal eig * P⁻¹ ∧
        ∀ k : Fin (m + m), (eig k).re = 0 := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  let sqr : Fin m → ℂ := fun j ↦ (Real.sqrt (r j) : ℂ)
  let sqrInv : Fin m → ℂ := fun j ↦ ((Real.sqrt (r j))⁻¹ : ℂ)
  have hsqr_ne : ∀ j : Fin m, sqr j ≠ 0 := fun j ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr j)).ne'
  let D := Matrix.diagonal sqr
  let Dinv := Matrix.diagonal sqrInv
  have hDD : D * D = Matrix.diagonal (fun j ↦ (r j : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    simp only [sqr, ← Complex.ofReal_mul, Real.mul_self_sqrt (hr j).le]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j
    exact mul_inv_cancel₀ (hsqr_ne j)
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j
    exact inv_mul_cancel₀ (hsqr_ne j)
  let Pblk : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.fromBlocks Q Q (-(Complex.I • (Q * D))) (Complex.I • (Q * D))
  let PblkInv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    ((1 / 2 : ℂ)) •
      Matrix.fromBlocks Q⁻¹ (Complex.I • (Dinv * Q⁻¹)) Q⁻¹ (-(Complex.I • (Dinv * Q⁻¹)))
  have hP_lr : Pblk * PblkInv = 1 := by
    dsimp only [Pblk, PblkInv]
    rw [Matrix.mul_smul, Matrix.fromBlocks_multiply]
    have hQD : (Q * D) * (Dinv * Q⁻¹) = 1 := by
      calc (Q * D) * (Dinv * Q⁻¹) = Q * (D * Dinv) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDDinv, Matrix.mul_one, Matrix.mul_nonsing_inv _ hQdet]
    have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQdet
    have h00 : Q * Q⁻¹ + Q * Q⁻¹ = (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [hQQ, ← two_smul ℂ]
    have h01 : Q * (Complex.I • (Dinv * Q⁻¹)) + Q * (-(Complex.I • (Dinv * Q⁻¹))) = 0 := by
      simp
    have h10 : -(Complex.I • (Q * D)) * Q⁻¹ + (Complex.I • (Q * D)) * Q⁻¹ = 0 := by
      simp
    have h11 : -(Complex.I • (Q * D)) * (Complex.I • (Dinv * Q⁻¹)) +
        (Complex.I • (Q * D)) * (-(Complex.I • (Dinv * Q⁻¹))) =
        (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.I_mul_I, hQD, neg_smul, neg_neg, one_smul, ← two_smul ℂ]
    rw [h00, h01, h10, h11]
    simp only [Matrix.fromBlocks_smul, smul_zero, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, Matrix.fromBlocks_one]
  have hP_rl : PblkInv * Pblk = 1 := by
    dsimp only [Pblk, PblkInv]
    rw [Matrix.smul_mul, Matrix.fromBlocks_multiply]
    have hQQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQdet
    have hDQ_inv : Dinv * Q⁻¹ * (Q * D) = 1 := by
      rw [Matrix.mul_assoc Dinv Q⁻¹, ← Matrix.mul_assoc Q⁻¹ Q D, hQQ, Matrix.one_mul, hDinvD]
    have h00 : Q⁻¹ * Q + (Complex.I • (Dinv * Q⁻¹)) * (-(Complex.I • (Q * D))) =
        (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [hQQ, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        hDQ_inv, neg_smul, neg_neg, one_smul, ← two_smul ℂ]
    have h01 : Q⁻¹ * Q + (Complex.I • (Dinv * Q⁻¹)) * (Complex.I • (Q * D)) = 0 := by
      rw [hQQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        hDQ_inv, neg_smul, one_smul, add_neg_cancel]
    have h10 : Q⁻¹ * Q + (-(Complex.I • (Dinv * Q⁻¹))) * (-(Complex.I • (Q * D))) = 0 := by
      rw [hQQ, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.I_mul_I, hDQ_inv, neg_smul, one_smul, add_neg_cancel]
    have h11 : Q⁻¹ * Q + (-(Complex.I • (Dinv * Q⁻¹))) * (Complex.I • (Q * D)) =
        (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [hQQ, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        hDQ_inv, neg_smul, neg_neg, one_smul, ← two_smul ℂ]
    rw [h00, h01, h10, h11]
    simp only [Matrix.fromBlocks_smul, smul_zero, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, Matrix.fromBlocks_one]
  let eigBlk : Fin m ⊕ Fin m → ℂ :=
    Sum.elim (fun j ↦ Complex.I * sqr j) (fun j ↦ -(Complex.I * sqr j))
  have hblock_mul : acousticWaveBlock L * Pblk = Pblk * Matrix.diagonal eigBlk := by
    rw [acousticWaveBlock_def]
    dsimp only [Pblk]
    rw [show Matrix.diagonal eigBlk =
        Matrix.fromBlocks (Matrix.diagonal fun j ↦ Complex.I * sqr j) 0 0
          (Matrix.diagonal fun j ↦ -(Complex.I * sqr j)) by
      ext (i | i) (j | j) <;> simp [eigBlk, Matrix.diagonal_apply]]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hdiagI : Matrix.diagonal (fun j ↦ Complex.I * sqr j) = Complex.I • D := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    have hdiagNI : Matrix.diagonal (fun j ↦ -(Complex.I * sqr j)) = -(Complex.I • D) := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    have h00 : (0 : Matrix (Fin m) (Fin m) ℂ) * Q + (-1) * -(Complex.I • (Q * D)) =
        Q * Matrix.diagonal (fun j ↦ Complex.I * sqr j) := by
      simp only [Matrix.zero_mul, zero_add, neg_mul, neg_neg, Matrix.one_mul, hdiagI,
        Matrix.mul_smul]
    have h01 : (0 : Matrix (Fin m) (Fin m) ℂ) * Q + (-1) * (Complex.I • (Q * D)) =
        Q * Matrix.diagonal (fun j ↦ -(Complex.I * sqr j)) := by
      simp only [Matrix.zero_mul, zero_add, neg_mul, Matrix.one_mul, hdiagNI,
        Matrix.mul_neg, Matrix.mul_smul]
    have h10 : L * Q + 0 * -(Complex.I • (Q * D)) =
        -(Complex.I • (Q * D)) * Matrix.diagonal (fun j ↦ Complex.I * sqr j) := by
      rw [Matrix.zero_mul, add_zero, hL, Matrix.mul_assoc _ Q⁻¹ Q,
        Matrix.nonsing_inv_mul _ hQdet, Matrix.mul_one, ← hDD, hdiagI,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_smul,
        one_smul, neg_neg, Matrix.mul_assoc]
    have h11 : L * Q + 0 * (Complex.I • (Q * D)) =
        (Complex.I • (Q * D)) * Matrix.diagonal (fun j ↦ -(Complex.I * sqr j)) := by
      rw [Matrix.zero_mul, add_zero, hL, Matrix.mul_assoc _ Q⁻¹ Q,
        Matrix.nonsing_inv_mul _ hQdet, Matrix.mul_one, ← hDD, hdiagNI,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_smul,
        one_smul, neg_neg, Matrix.mul_assoc]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    congr 1
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))
  let P := e Pblk
  let Pinv := e PblkInv
  let eig : Fin (m + m) → ℂ := eigBlk ∘ finSumFinEquiv.symm
  refine ⟨P, eig, ⟨⟨P, Pinv, by rw [← map_mul, hP_lr, map_one],
    by rw [← map_mul, hP_rl, map_one]⟩, rfl⟩, ?_, ?_⟩
  · have hP_inv : P⁻¹ = Pinv := Matrix.inv_eq_right_inv (by rw [← map_mul, hP_lr, map_one])
    have hD_eq : e (Matrix.diagonal eigBlk) = Matrix.diagonal eig := by
      ext i j; simp [e, eig, Matrix.diagonal_apply]
    have hblk_eq : acousticWaveBlock L = Pblk * Matrix.diagonal eigBlk * PblkInv := by
      rw [← hblock_mul, Matrix.mul_assoc, hP_lr, Matrix.mul_one]
    rw [hP_inv, ← hD_eq]
    change e (acousticWaveBlock L) = e Pblk * e (Matrix.diagonal eigBlk) * e PblkInv
    rw [← map_mul, ← map_mul, hblk_eq]
  · intro k
    cases hk : finSumFinEquiv.symm k with
    | inl j => simp [eig, hk, eigBlk, sqr]
    | inr j => simp [eig, hk, eigBlk, sqr]

/-- Explicit `m = 1` witness showing that `-i ∈ σ(acousticWaveMatrix 1)` has negative imaginary
part `-1 < 0`, so `σ(acousticWaveMatrix L) ⊆ i ℝ ⊆ ℂ⁺` rather than `i ℝ⁺`. -/
theorem acousticWaveBlock_neg_imag_eigenvalue_witness :
    (-Complex.I) ∈ spectrum ℂ (acousticWaveMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      (-Complex.I).im = -1 := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1))
  have hconj : acousticWaveMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      e (acousticWaveBlock (1 : Matrix (Fin 1) (Fin 1) ℂ)) := rfl
  rw [hconj, AlgEquiv.spectrum_eq, mem_spectrum_acousticWaveBlock_iff]
  refine ⟨?_, by simp⟩
  rw [show -((-Complex.I) ^ 2) = (1 : ℂ) by rw [neg_sq, Complex.I_sq]; norm_num,
    spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, sub_self]
  exact not_isUnit_zero

end PDEOperators

/-! ### Section 2: Periodic 1D advection–diffusion discretization -/

section AdvectionDiffusionDiscretization

/-- First row of the periodic 1D centered-difference advection–diffusion matrix
`(2 ν N_x²) e_0 + (-ν N_x² - N_x / 2) e_1 + (-ν N_x² + N_x / 2) e_{-1}`. -/
noncomputable def advectionDiffusionRow (N_x : ℕ) [NeZero N_x] (ν : ℝ) (k : Fin N_x) : ℝ :=
  (if k = 0 then 2 * ν * (N_x : ℝ) ^ 2 else 0) +
    (if k = 1 then -(ν * (N_x : ℝ) ^ 2) - (N_x : ℝ) / 2 else 0) +
    (if k = (-1 : Fin N_x) then -(ν * (N_x : ℝ) ^ 2) + (N_x : ℝ) / 2 else 0)

/-- Definitional unfolding of `advectionDiffusionRow`. -/
lemma advectionDiffusionRow_def (N_x : ℕ) [NeZero N_x] (ν : ℝ) (k : Fin N_x) :
    advectionDiffusionRow N_x ν k =
      (if k = 0 then 2 * ν * (N_x : ℝ) ^ 2 else 0) +
        (if k = 1 then -(ν * (N_x : ℝ) ^ 2) - (N_x : ℝ) / 2 else 0) +
        (if k = (-1 : Fin N_x) then -(ν * (N_x : ℝ) ^ 2) + (N_x : ℝ) / 2 else 0) := rfl

/-- Periodic 1D centered-difference advection–diffusion spatial matrix `A`
on `N_x` spatial grid points with viscosity `ν` and mesh size `Δx = 1 / N_x`. -/
noncomputable def advectionDiffusionMatrix (N_x : ℕ) [NeZero N_x] (ν : ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℝ :=
  Matrix.rowCirculant (advectionDiffusionRow N_x ν)

/-- Definitional unfolding of `advectionDiffusionMatrix`. -/
lemma advectionDiffusionMatrix_def (N_x : ℕ) [NeZero N_x] (ν : ℝ) :
    advectionDiffusionMatrix N_x ν = Matrix.rowCirculant (advectionDiffusionRow N_x ν) := rfl

/-- Exact centered-difference tridiagonal-plus-corner entrywise formula for
`advectionDiffusionMatrix N_x ν` when `3 ≤ N_x` (`Δx = 1 / N_x`). -/
theorem advectionDiffusionMatrix_apply_of_three_le {N_x : ℕ} (hN : 3 ≤ N_x) (ν : ℝ)
    (i j : Fin N_x) :
    let _ : NeZero N_x := ⟨by omega⟩
    let Δx : ℝ := 1 / (N_x : ℝ)
    advectionDiffusionMatrix N_x ν i j =
      if j = i then 2 * ν / Δx ^ 2
      else if j = i + 1 then -(ν / Δx ^ 2) - 1 / (2 * Δx)
      else if j = i - 1 then -(ν / Δx ^ 2) + 1 / (2 * Δx)
      else 0 := by
  have : NeZero N_x := ⟨by omega⟩
  intro Δx
  have h10 : (1 : Fin N_x) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    have h1val : ((1 : Fin N_x) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [h1val, Fin.val_zero] at hval
    exact one_ne_zero hval
  have hm10 : (-1 : Fin N_x) ≠ 0 := by
    intro h
    have : (-1 : Fin N_x) + 1 = 0 + 1 := congrArg (· + 1) h
    rw [neg_add_cancel, zero_add] at this
    exact h10 this.symm
  have h1m1 : (1 : Fin N_x) ≠ -1 := by
    intro h
    have hval := congrArg Fin.val (congrArg (· + 1) h)
    rw [neg_add_cancel, Fin.val_zero] at hval
    have h1val : ((1 : Fin N_x) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have h2 : ((1 : Fin N_x) + 1).val = 2 := by
      rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
    rw [h2] at hval
    omega
  rw [advectionDiffusionMatrix_def, Matrix.rowCirculant_apply, advectionDiffusionRow_def]
  by_cases hij : j = i
  · subst hij
    simp [h10.symm, hm10.symm]
  · have hji0 : j - i ≠ 0 := sub_ne_zero.mpr hij
    by_cases hij1 : j = i + 1
    · subst hij1
      simp only [add_sub_cancel_left, h10, h1m1, ite_true, ite_false, hij, zero_add, add_zero]
      simp; ring
    · have hji1 : j - i ≠ 1 := fun h ↦ hij1 (eq_add_of_sub_eq' h)
      by_cases hijm1 : j = i - 1
      · subst hijm1
        have hsub : i - 1 - i = (-1 : Fin N_x) := by rw [sub_eq_add_neg]; abel
        simp only [hsub, hm10, h1m1.symm, ite_true, ite_false, hij, hij1, zero_add]
        simp; ring
      · have hjim1 : j - i ≠ -1 := fun h ↦ hijm1 (by
          calc j = (j - i) + i := (sub_add_cancel j i).symm
            _ = (-1) + i := by rw [h]
            _ = i - 1 := by rw [sub_eq_add_neg, add_comm])
        simp [hij, hij1, hijm1, hji0, hji1, hjim1]

/-- Exact eigenvalue of `advectionDiffusionMatrix N_x ν` at Fourier mode `k : Fin N_x`:
`2 ν N_x² (1 - cos(2π k / N_x)) - i N_x sin(2π k / N_x)`. -/
noncomputable def advectionDiffusionEigenvalue (N_x : ℕ) (ν : ℝ) (k : Fin N_x) : ℂ :=
  Complex.ofReal (2 * ν * (N_x : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) / (N_x : ℝ)))) -
    Complex.I * Complex.ofReal ((N_x : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / (N_x : ℝ)))

/-- Definitional unfolding of `advectionDiffusionEigenvalue`. -/
lemma advectionDiffusionEigenvalue_def (N_x : ℕ) (ν : ℝ) (k : Fin N_x) :
    advectionDiffusionEigenvalue N_x ν k =
      Complex.ofReal (2 * ν * (N_x : ℝ) ^ 2 *
        (1 - Real.cos (2 * Real.pi * (k : ℝ) / (N_x : ℝ)))) -
      Complex.I * Complex.ofReal ((N_x : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / (N_x : ℝ))) := rfl

private lemma posDFTMatrix_add_apply (N : ℕ) [NeZero N] (i m k : Fin N) :
    Matrix.posDFTMatrix N (i + m) k =
      Matrix.posDFTMatrix N i k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Matrix.posDFTMatrix_apply, Matrix.posDFTMatrix_apply,
    mul_assoc ((Real.sqrt N : ℂ)⁻¹), ← Complex.exp_add]
  congr 1
  have hmod : (((i + m : Fin N) : ℕ) : ℂ) = (i : ℂ) + (m : ℂ) -
      ((((i : ℕ) + (m : ℕ)) / N : ℕ) : ℂ) * (N : ℂ) := by
    have hnat : ((i + m : Fin N) : ℕ) = ((i : ℕ) + (m : ℕ)) % N := Fin.val_add i m
    have hcast : ((N * (((i : ℕ) + (m : ℕ)) / N) + ((i : ℕ) + (m : ℕ)) % N : ℕ) : ℂ) =
        (((i : ℕ) + (m : ℕ) : ℕ) : ℂ) := congrArg Nat.cast (Nat.div_add_mod _ _)
    push_cast at hcast
    rw [hnat]
    linear_combination hcast
  have hexp_shift :
      Complex.exp (2 * Real.pi * Complex.I * ((i + m : Fin N) : ℂ) * (k : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) + (m : ℂ)) * (k : ℂ) / (N : ℂ) -
          ((((((i : ℕ) + (m : ℕ)) / N : ℕ) * (k : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I))) := by
    congr 1; rw [hmod]; push_cast; field_simp [hNne]
  rw [hexp_shift, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]
  congr 1; ring

private lemma rowCirculant_mul_posDFTMatrix {N : ℕ} [NeZero N] (a : Fin N → ℝ) :
    (Matrix.rowCirculant a).map Complex.ofReal * Matrix.posDFTMatrix N =
      Matrix.posDFTMatrix N * Matrix.diagonal (fun k : Fin N ↦
        ∑ m : Fin N, (a m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [Matrix.map_apply, Matrix.rowCirculant_apply]
  rw [← Fintype.sum_equiv (Equiv.addLeft i) (fun m ↦ (a m : ℂ) *
      (Matrix.posDFTMatrix N i k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)))) _ fun m ↦ by
    rw [Equiv.coe_addLeft]
    dsimp only
    rw [add_sub_cancel_left, posDFTMatrix_add_apply]]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Unitary DFT diagonalization of `advectionDiffusionMatrix`**: for `[NeZero N_x]`,
`P = Matrix.posDFTMatrix N_x` is unitary (`IsUnit P`) and
`A = P * diagonal (advectionDiffusionEigenvalue N_x ν) * P⁻¹`. -/
theorem advectionDiffusionMatrix_diagonalization {N_x : ℕ} [NeZero N_x] (ν : ℝ) :
    IsUnit (Matrix.posDFTMatrix N_x) ∧
      (advectionDiffusionMatrix N_x ν).map Complex.ofReal =
        Matrix.posDFTMatrix N_x * Matrix.diagonal (advectionDiffusionEigenvalue N_x ν) *
          (Matrix.posDFTMatrix N_x)⁻¹ := by
  let P := Matrix.posDFTMatrix N_x
  have hPPstar : P * Pᴴ = 1 := Matrix.posDFTMatrix_mul_conjTranspose_self N_x
  have hPstarP : Pᴴ * P = 1 := Matrix.posDFTMatrix_conjTranspose_mul_self N_x
  have hPunit : IsUnit P := ⟨⟨P, Pᴴ, hPPstar, hPstarP⟩, rfl⟩
  have hPinv : P⁻¹ = Pᴴ := Matrix.inv_eq_right_inv hPPstar
  refine ⟨hPunit, ?_⟩
  rw [advectionDiffusionMatrix_def]
  have hmu : (fun k : Fin N_x ↦ ∑ m : Fin N_x, (advectionDiffusionRow N_x ν m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N_x : ℂ))) =
      advectionDiffusionEigenvalue N_x ν := by
    funext k
    let e : Fin N_x → ℂ := fun m ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N_x : ℂ))
    have he0 : e 0 = 1 := by simp [e]
    have he_neg : e (-1 : Fin N_x) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (N_x : ℂ))) := by
      have hNne : (N_x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_x)
      by_cases h1 : N_x = 1
      · subst h1
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0; simp [e]
      · have hgt : 1 < N_x := by have := NeZero.pos N_x; omega
        have h1val : ((1 : Fin N_x) : ℕ) = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt hgt
        have hval : ((-1 : Fin N_x) : ℕ) = N_x - 1 := by
          rw [Fin.val_neg' (1 : Fin N_x), h1val, Nat.mod_eq_of_lt (by omega)]
        dsimp only [e]
        rw [hval, Nat.cast_sub (by omega : 1 ≤ N_x), Nat.cast_one]
        have heq : 2 * Real.pi * Complex.I * (k : ℂ) * ((N_x : ℂ) - 1) / (N_x : ℂ) =
            -(2 * Real.pi * Complex.I * (k : ℂ) / (N_x : ℂ)) +
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hNne]; ring
        rw [heq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have he1 : e 1 = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N_x : ℂ)) := by
      by_cases h1 : N_x = 1
      · subst h1
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0; simp [e]
      · have hgt : 1 < N_x := by have := NeZero.pos N_x; omega
        have h1val : ((1 : Fin N_x) : ℕ) = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt hgt
        dsimp only [e]; rw [h1val, Nat.cast_one, mul_one]
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / (N_x : ℝ)
    have hcos_sin : e 1 + e (-1) = ((2 * Real.cos θ : ℝ) : ℂ) ∧
        e 1 - e (-1) = 2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
      have hθ1 : 2 * Real.pi * Complex.I * (k : ℂ) / (N_x : ℂ) = (θ : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      rw [he1, he_neg, hθ1, ← neg_mul,
        show (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      constructor <;> push_cast <;> ring
    have hsum : ∑ m : Fin N_x, (advectionDiffusionRow N_x ν m : ℂ) * e m =
        ((2 * ν * (N_x : ℝ) ^ 2 : ℝ) : ℂ) * e 0 +
          ((-(ν * (N_x : ℝ) ^ 2) - (N_x : ℝ) / 2 : ℝ) : ℂ) * e 1 +
          ((-(ν * (N_x : ℝ) ^ 2) + (N_x : ℝ) / 2 : ℝ) : ℂ) * e (-1) := by
      simp_rw [advectionDiffusionRow_def, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [Finset.sum_eq_single 1]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_single (-1 : Fin N_x)]
        · simp; ring
        · intro b _ hb; simp [hb]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum, he0, advectionDiffusionEigenvalue_def]
    change _ = ((2 * ν * (N_x : ℝ) ^ 2 * (1 - Real.cos θ) : ℝ) : ℂ) -
      Complex.I * (((N_x : ℝ) * Real.sin θ : ℝ) : ℂ)
    rw [show ((2 * ν * (N_x : ℝ) ^ 2 : ℝ) : ℂ) * 1 +
          ((-(ν * (N_x : ℝ) ^ 2) - (N_x : ℝ) / 2 : ℝ) : ℂ) * e 1 +
          ((-(ν * (N_x : ℝ) ^ 2) + (N_x : ℝ) / 2 : ℝ) : ℂ) * e (-1) =
        ((2 * ν * (N_x : ℝ) ^ 2 : ℝ) : ℂ) -
          ((ν * (N_x : ℝ) ^ 2 : ℝ) : ℂ) * (e 1 + e (-1)) -
          (((N_x : ℝ) / 2 : ℝ) : ℂ) * (e 1 - e (-1)) by push_cast; ring,
      hcos_sin.1, hcos_sin.2]
    push_cast; ring
  have hmul := rowCirculant_mul_posDFTMatrix (advectionDiffusionRow N_x ν)
  rw [hmu] at hmul
  calc (Matrix.rowCirculant (advectionDiffusionRow N_x ν)).map Complex.ofReal
      = ((Matrix.rowCirculant (advectionDiffusionRow N_x ν)).map Complex.ofReal * P) * P⁻¹ := by
          rw [Matrix.mul_assoc, hPinv, hPPstar, Matrix.mul_one]
    _ = P * Matrix.diagonal (advectionDiffusionEigenvalue N_x ν) * P⁻¹ := by rw [hmul]

/-- For `ν ≥ 0` and `[NeZero N_x]`, `advectionDiffusionMatrix N_x ν` has right-half-plane
spectrum `σ(A) ⊆ ℂ⁺`. -/
theorem isRightHalfPlaneSpectrum_advectionDiffusionMatrix {N_x : ℕ} [NeZero N_x]
    {ν : ℝ} (hν : 0 ≤ ν) :
    IsRightHalfPlaneSpectrum ((advectionDiffusionMatrix N_x ν).map Complex.ofReal) := by
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := N_x) ν
  rw [isRightHalfPlaneSpectrum_iff_forall_re_nonneg hP hdiag]
  intro k
  simp only [advectionDiffusionEigenvalue_def, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
    sub_zero]
  have hcos : 0 ≤ 1 - Real.cos (2 * Real.pi * (k : ℝ) / (N_x : ℝ)) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  positivity

end AdvectionDiffusionDiscretization

/-! ### Section 3: Two-stage SDIRK family and stability analysis -/

section SDIRKMethods

/-- Two-parameter two-stage order-2 SDIRK Butcher tableau:
diagonal parameter `γ`, first weight `b ≠ 1`, second subdiagonal entry
`γ̃ = (1 / 2 - γ b) / (1 - b) - γ`. -/
noncomputable def sdirk2Tableau (γ b : ℝ) (_hb : b ≠ 1) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => γ
    | 1, 0 => (1 / 2 - γ * b) / (1 - b) - γ
    | 1, 1 => γ
    | _, _ => 0
  weights := fun i ↦ if i = 0 then b else 1 - b
  nodes := fun i ↦ if i = 0 then γ else (1 / 2 - γ * b) / (1 - b)

/-- Definitional unfolding of `sdirk2Tableau`. -/
lemma sdirk2Tableau_def (γ b : ℝ) (hb : b ≠ 1) :
    sdirk2Tableau γ b hb =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => γ | 1, 0 => (1 / 2 - γ * b) / (1 - b) - γ | 1, 1 => γ | _, _ => 0,
       fun i ↦ if i = 0 then b else 1 - b,
       fun i ↦ if i = 0 then γ else (1 / 2 - γ * b) / (1 - b)⟩ := rfl

@[simp, grind =] lemma sdirk2Tableau_matrix_00 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).matrix 0 0 = γ := rfl
@[simp, grind =] lemma sdirk2Tableau_matrix_01 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).matrix 0 1 = 0 := rfl
@[simp, grind =] lemma sdirk2Tableau_matrix_10 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).matrix 1 0 = (1 / 2 - γ * b) / (1 - b) - γ := rfl
@[simp, grind =] lemma sdirk2Tableau_matrix_11 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).matrix 1 1 = γ := rfl
@[simp, grind =] lemma sdirk2Tableau_weights_0 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).weights 0 = b := rfl
@[simp, grind =] lemma sdirk2Tableau_weights_1 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).weights 1 = 1 - b := rfl
@[simp, grind =] lemma sdirk2Tableau_nodes_0 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).nodes 0 = γ := rfl
@[simp, grind =] lemma sdirk2Tableau_nodes_1 (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).nodes 1 = (1 / 2 - γ * b) / (1 - b) := rfl

/-- `sdirk2Tableau γ b hb` is node-consistent. -/
theorem sdirk2Tableau_isNodeConsistent (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- `sdirk2Tableau γ b hb` is diagonally implicit. -/
theorem sdirk2Tableau_isDiagonallyImplicit (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `sdirk2Tableau γ b hb` satisfies the classical order-2 Butcher conditions. -/
theorem sdirk2Tableau_isOrderTwo (γ b : ℝ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have h1mb : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  refine ⟨by simp [Fin.sum_univ_two], ?_⟩
  simp only [Fin.sum_univ_two, sdirk2Tableau_weights_0, sdirk2Tableau_weights_1,
    sdirk2Tableau_nodes_0, sdirk2Tableau_nodes_1]
  field_simp [h1mb]
  ring

/-- Determinant of the stage stability pencil `(sdirk2Tableau γ b hb).stabilityPencil (-z)`. -/
theorem det_sdirk2Tableau_stabilityPencil (γ b : ℝ) (hb : b ≠ 1) (z : ℂ) :
    ((sdirk2Tableau γ b hb).stabilityPencil (-z)).det = ((γ : ℂ) * z + 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [ButcherTableau.stabilityPencil_apply]
  ring

/-- Explicit rational formula for `(sdirk2Tableau γ b hb).stabilityFunction (-z)` of the
two-stage order-2 SDIRK family. -/
theorem sdirk2Tableau_stabilityFunction (γ b : ℝ) (hb : b ≠ 1) {z : ℂ}
    (hz : (γ : ℂ) * z + 1 ≠ 0) :
    (sdirk2Tableau γ b hb).stabilityFunction (-z) =
      (((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * z ^ 2 - ((2 - 4 * γ : ℝ) : ℂ) * z + 2) /
        (2 * ((γ : ℂ) * z + 1) ^ 2) := by
  have hdet : ((sdirk2Tableau γ b hb).stabilityPencil (-z)).det ≠ 0 := by
    rw [det_sdirk2Tableau_stabilityPencil]; exact pow_ne_zero 2 hz
  rw [(sdirk2Tableau γ b hb).stabilityFunction_eq_det_div hdet,
    det_sdirk2Tableau_stabilityPencil, Matrix.det_fin_two]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    one_mul, Matrix.one_apply, Fin.isValue, Fin.zero_ne_one, ite_true, ite_false,
    sdirk2Tableau_matrix_00, sdirk2Tableau_matrix_01, sdirk2Tableau_matrix_10,
    sdirk2Tableau_matrix_11, sdirk2Tableau_weights_0, sdirk2Tableau_weights_1]
  have h1mb : (1 - (b : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hb.symm)
  have hden2 : (2 * ((γ : ℂ) * z + 1) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hz)
  rw [div_eq_div_iff (pow_ne_zero 2 hz) hden2]
  push_cast
  field_simp [h1mb]
  ring

/-- Exact real polynomial identity for `|den(z)|² - |num(z)|²` of the 2-stage SDIRK stability
function at `z = x + i y`. -/
theorem sdirk2_norm_diff_sq_identity (γ : ℝ) (z : ℂ) :
    Complex.normSq (2 * ((γ : ℂ) * z + 1) ^ 2) -
        Complex.normSq (((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * z ^ 2 -
          ((2 - 4 * γ : ℝ) : ℂ) * z + 2) =
      8 * z.re + 8 * (4 * γ - 1) * z.re ^ 2 +
        4 * ((3 * γ - 1) ^ 2 + γ ^ 2) * z.re * (z.re ^ 2 + z.im ^ 2) +
        (4 * γ - 1) * (2 * γ - 1) ^ 2 * (z.re ^ 2 + z.im ^ 2) ^ 2 := by
  simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Exact $A$-stability characterization for the order-2 two-stage SDIRK family (`0 < γ`):
`sdirk2Tableau γ b hb` is $A$-stable if and only if `1 / 4 ≤ γ`. -/
theorem sdirk2Tableau_isAStable_iff {γ b : ℝ} (hγ : 0 < γ) (hb : b ≠ 1) :
    (sdirk2Tableau γ b hb).IsAStable ↔ 1 / 4 ≤ γ := by
  constructor
  · intro hast
    by_contra! hlt
    have hI := (hast (-Complex.I) (by simp)).2
    have hz : (γ : ℂ) * Complex.I + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    rw [← neg_neg Complex.I, neg_neg, sdirk2Tableau_stabilityFunction γ b hb hz, norm_div] at hI
    have hden_ne : 2 * ((γ : ℂ) * Complex.I + 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hz)
    have hden_pos : 0 < ‖2 * ((γ : ℂ) * Complex.I + 1) ^ 2‖ := norm_pos_iff.mpr hden_ne
    have hle : ‖(((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * Complex.I ^ 2 -
        ((2 - 4 * γ : ℝ) : ℂ) * Complex.I + 2)‖ ^ 2 ≤
        ‖2 * ((γ : ℂ) * Complex.I + 1) ^ 2‖ ^ 2 := by
      have h1 : ‖(((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * Complex.I ^ 2 -
          ((2 - 4 * γ : ℝ) : ℂ) * Complex.I + 2)‖ ≤
          ‖2 * ((γ : ℂ) * Complex.I + 1) ^ 2‖ := (div_le_one hden_pos).mp hI
      nlinarith [norm_nonneg (((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * Complex.I ^ 2 -
        ((2 - 4 * γ : ℝ) : ℂ) * Complex.I + 2), hden_pos]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hle
    have hid := sdirk2_norm_diff_sq_identity γ Complex.I
    simp only [Complex.I_re, Complex.I_im, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero,
      one_pow] at hid
    have hneg : (4 * γ - 1) * (2 * γ - 1) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
    linarith
  · intro hγ4 z hz_re
    let w : ℂ := -z
    have hw_re : 0 ≤ w.re := by simp [w, hz_re]
    have hz_ne : (γ : ℂ) * w + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.one_re, Complex.zero_re] at hre
      nlinarith
    have hdet : ((sdirk2Tableau γ b hb).stabilityPencil z).det ≠ 0 := by
      rw [show z = -w from (neg_neg z).symm, det_sdirk2Tableau_stabilityPencil]
      exact pow_ne_zero 2 hz_ne
    refine ⟨hdet, ?_⟩
    rw [show z = -w from (neg_neg z).symm, sdirk2Tableau_stabilityFunction γ b hb hz_ne, norm_div]
    have hden_ne : 2 * ((γ : ℂ) * w + 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hz_ne)
    refine (div_le_one (norm_pos_iff.mpr hden_ne)).mpr ?_
    have hid := sdirk2_norm_diff_sq_identity γ w
    have hdiff_nonneg : 0 ≤ Complex.normSq (2 * ((γ : ℂ) * w + 1) ^ 2) -
        Complex.normSq (((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * w ^ 2 -
          ((2 - 4 * γ : ℝ) : ℂ) * w + 2) := by
      rw [hid]
      have h4g : 0 ≤ 4 * γ - 1 := by linarith
      positivity
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdiff_nonneg
    nlinarith [norm_nonneg (2 * ((γ : ℂ) * w + 1) ^ 2),
      norm_nonneg (((2 * γ ^ 2 - 4 * γ + 1 : ℝ) : ℂ) * w ^ 2 - ((2 - 4 * γ : ℝ) : ℂ) * w + 2)]

/-- Conditionally stable 2nd-order SDIRK tableau (`γ = 0.2 = 1 / 5`, `b = 1 / 2`). -/
noncomputable def sdirk2CondTableau : ButcherTableau 2 :=
  sdirk2Tableau (1 / 5) (1 / 2) (by norm_num)

/-- Definitional unfolding of `sdirk2CondTableau`. -/
lemma sdirk2CondTableau_def :
    sdirk2CondTableau = sdirk2Tableau (1 / 5) (1 / 2) (by norm_num) := rfl

/-- `sdirk2CondTableau` satisfies the order-2 Butcher conditions. -/
theorem sdirk2CondTableau_isOrderTwo : sdirk2CondTableau.IsOrderTwo :=
  sdirk2Tableau_isOrderTwo _ _ _

/-- `sdirk2CondTableau` is NOT $A$-stable (`γ = 1 / 5 < 1 / 4`). -/
theorem not_sdirk2CondTableau_isAStable : ¬ sdirk2CondTableau.IsAStable := by
  rw [sdirk2CondTableau_def, sdirk2Tableau_isAStable_iff (by norm_num) (by norm_num)]
  norm_num

/-- Unconditionally stable 3rd-order SDIRK tableau (`γ = (3 + √3) / 6`, `b = 1 / 2`). -/
noncomputable def sdirk3UncondTableau : ButcherTableau 2 :=
  sdirk2Tableau ((3 + Real.sqrt 3) / 6) (1 / 2) (by norm_num)

/-- Definitional unfolding of `sdirk3UncondTableau`. -/
lemma sdirk3UncondTableau_def :
    sdirk3UncondTableau = sdirk2Tableau ((3 + Real.sqrt 3) / 6) (1 / 2) (by norm_num) := rfl

/-- `sdirk3UncondTableau` satisfies the classical order-3 Butcher conditions. -/
theorem sdirk3UncondTableau_isOrderThree : sdirk3UncondTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨sdirk2Tableau_isOrderTwo _ _ _, ?_, ?_⟩
  · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [sdirk3UncondTableau_def, Fin.sum_univ_two, sdirk2Tableau_weights_0,
      sdirk2Tableau_weights_1, sdirk2Tableau_nodes_0, sdirk2Tableau_nodes_1]
    ring_nf; rw [hsq3]; ring
  · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [sdirk3UncondTableau_def, Fin.sum_univ_two, sdirk2Tableau_weights_0,
      sdirk2Tableau_weights_1, sdirk2Tableau_matrix_00, sdirk2Tableau_matrix_01,
      sdirk2Tableau_matrix_10, sdirk2Tableau_matrix_11, sdirk2Tableau_nodes_0,
      sdirk2Tableau_nodes_1]
    ring_nf; rw [hsq3]; ring

/-- `sdirk3UncondTableau` is $A$-stable (`γ = (3 + √3) / 6 ≥ 1 / 4`). -/
theorem sdirk3UncondTableau_isAStable : sdirk3UncondTableau.IsAStable := by
  have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [sdirk3UncondTableau_def, sdirk2Tableau_isAStable_iff (by linarith) (by norm_num)]
  linarith

/-- At `N_x = 100`, `Δt = 0.02 = 1 / 50`, and `ν = 10⁻³`, the conditionally stable scheme
`sdirk2CondTableau` satisfies `|R(Δt λ)| ≤ 1` for every eigenvalue `λ ∈ σ(A)` of the discrete
advection–diffusion matrix, and therefore the block `α`-circulant PinT iteration
converges at rate `α / (1 - α)` for all `0 ≤ α < 1`. -/
theorem sdirk2CondTableau_stable_advectionDiffusion_100 :
    let A := (advectionDiffusionMatrix 100 (1 / 1000)).map Complex.ofReal
    let Δt : ℝ := 1 / 50
    (∀ lam ∈ spectrum ℂ A,
      (sdirk2CondTableau.stabilityPencil (-(Δt : ℂ) * lam)).det ≠ 0 ∧
        ‖sdirk2CondTableau.stabilityFunction (-(Δt : ℂ) * lam)‖ ≤ 1) ∧
    (∀ {N_t : ℕ} {α : ℝ}, 0 ≤ α → α < 1 →
      ∀ {b uExact : Fin N_t × Fin 100 → ℂ} (u₀ : Fin N_t × Fin 100 → ℂ),
        oneStepAllAtOnce N_t (rkStabilityMatrix sdirk2CondTableau Δt A) *ᵥ uExact = b →
        IsUnit (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix sdirk2CondTableau Δt A)) ∧
          (∀ k : ℕ, ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ (Matrix.posDFTMatrix 100)⁻¹) *ᵥ
              (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix sdirk2CondTableau Δt A))
                (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix sdirk2CondTableau Δt A))
                b u₀ (k + 1) - uExact)‖ ≤
            (α / (1 - α)) *
              ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ (Matrix.posDFTMatrix 100)⁻¹) *ᵥ
                (precondIter (oneStepAllAtOnce N_t (rkStabilityMatrix sdirk2CondTableau Δt A))
                  (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix sdirk2CondTableau Δt A))
                  b u₀ k - uExact)‖)) := by
  dsimp only
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := 100) (1 / 1000)
  have hspec_stab :
      ∀ lam ∈ spectrum ℂ ((advectionDiffusionMatrix 100 (1 / 1000)).map Complex.ofReal),
        (sdirk2CondTableau.stabilityPencil (-((1 / 50 : ℝ) : ℂ) * lam)).det ≠ 0 ∧
          ‖sdirk2CondTableau.stabilityFunction (-((1 / 50 : ℝ) : ℂ) * lam)‖ ≤ 1 := by
    intro lam hlam
    obtain ⟨k, rfl⟩ := (mem_spectrum_iff_of_diagonalized hP hdiag).mp hlam
    let c : ℝ := Real.cos (2 * Real.pi * (k : ℝ) / (100 : ℝ))
    let s : ℝ := Real.sin (2 * Real.pi * (k : ℝ) / (100 : ℝ))
    let z : ℂ := ((1 / 50 : ℝ) : ℂ) * advectionDiffusionEigenvalue 100 (1 / 1000) k
    have hx : z.re = (2 / 5 : ℝ) * (1 - c) := by
      simp only [z, advectionDiffusionEigenvalue_def, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        sub_self, sub_zero, c]
      norm_num; ring
    have hy : z.im = -(2 : ℝ) * s := by
      simp only [z, advectionDiffusionEigenvalue_def, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, add_zero, s]
      norm_num; ring
    have hx0 : 0 ≤ z.re := by
      rw [hx]; linarith [Real.cos_le_one (2 * Real.pi * (k : ℝ) / (100 : ℝ))]
    have hz_ne : ((1 / 5 : ℝ) : ℂ) * z + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hdet : (sdirk2CondTableau.stabilityPencil (-((1 / 50 : ℝ) : ℂ) *
        advectionDiffusionEigenvalue 100 (1 / 1000) k)).det ≠ 0 := by
      rw [neg_mul,
        show ((1 / 50 : ℝ) : ℂ) * advectionDiffusionEigenvalue 100 (1 / 1000) k = z from rfl,
        sdirk2CondTableau_def, det_sdirk2Tableau_stabilityPencil]
      exact pow_ne_zero 2 hz_ne
    refine ⟨hdet, ?_⟩
    rw [neg_mul,
      show ((1 / 50 : ℝ) : ℂ) * advectionDiffusionEigenvalue 100 (1 / 1000) k = z from rfl,
      sdirk2CondTableau_def, sdirk2Tableau_stabilityFunction _ _ _ hz_ne, norm_div]
    have hden_ne : 2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hz_ne)
    refine (div_le_one (norm_pos_iff.mpr hden_ne)).mpr ?_
    let u : ℝ := (1 - c) / 2
    let v : ℝ := (1 + c) / 2
    have hu0 : 0 ≤ u := by
      have hc : c ≤ 1 := Real.cos_le_one _
      dsimp only [u]; linarith
    have hv0 : 0 ≤ v := by
      have hc : -1 ≤ c := Real.neg_one_le_cos _
      dsimp only [v]; linarith
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hid := sdirk2_norm_diff_sq_identity (1 / 5) z
    have hy2 : z.im ^ 2 = 16 * u * v := by
      rw [hy]
      have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
      dsimp only [u, v]
      calc (-2 * s) ^ 2 = 4 * s ^ 2 := by ring
        _ = 4 * (1 - c ^ 2) := by rw [hs2]
        _ = 16 * ((1 - c) / 2) * ((1 + c) / 2) := by ring
    have hr2 : z.re ^ 2 + z.im ^ 2 = 16 / 25 * u ^ 2 + 16 * u * v := by
      rw [hx, hy2, show 1 - c = 2 * u by dsimp only [u]; ring]; ring
    have hu_rel : z.re = 4 / 5 * u := by
      rw [hx, show 1 - c = 2 * u by dsimp only [u]; ring]; ring
    have huv : u + v = 1 := by dsimp only [u, v]; ring
    have hpoly_eq :
        8 * z.re + 8 * (4 * (1 / 5 : ℝ) - 1) * z.re ^ 2 +
          4 * ((3 * (1 / 5 : ℝ) - 1) ^ 2 + (1 / 5 : ℝ) ^ 2) * z.re * (z.re ^ 2 + z.im ^ 2) +
          (4 * (1 / 5 : ℝ) - 1) * (2 * (1 / 5 : ℝ) - 1) ^ 2 * (z.re ^ 2 + z.im ^ 2) ^ 2 =
        2 * u * ((16 / 5 : ℝ) * v ^ 3 + (624 / 125 : ℝ) * u * v ^ 2 +
          (41136 / 3125 : ℝ) * u ^ 2 * v + (224848 / 78125 : ℝ) * u ^ 3) := by
      rw [hr2, hu_rel]
      calc 8 * (4 / 5 * u) + 8 * (4 * (1 / 5 : ℝ) - 1) * (4 / 5 * u) ^ 2 +
            4 * ((3 * (1 / 5 : ℝ) - 1) ^ 2 + (1 / 5 : ℝ) ^ 2) * (4 / 5 * u) *
              (16 / 25 * u ^ 2 + 16 * u * v) +
            (4 * (1 / 5 : ℝ) - 1) * (2 * (1 / 5 : ℝ) - 1) ^ 2 *
              (16 / 25 * u ^ 2 + 16 * u * v) ^ 2
          = 8 * (4 / 5 * u) * (u + v) ^ 3 + 8 * (4 * (1 / 5 : ℝ) - 1) * (4 / 5 * u) ^ 2 *
              (u + v) ^ 2 +
            4 * ((3 * (1 / 5 : ℝ) - 1) ^ 2 + (1 / 5 : ℝ) ^ 2) * (4 / 5 * u) *
              (16 / 25 * u ^ 2 + 16 * u * v) * (u + v) +
            (4 * (1 / 5 : ℝ) - 1) * (2 * (1 / 5 : ℝ) - 1) ^ 2 *
              (16 / 25 * u ^ 2 + 16 * u * v) ^ 2 := by rw [huv]; ring
        _ = 2 * u * ((16 / 5 : ℝ) * v ^ 3 + (624 / 125 : ℝ) * u * v ^ 2 +
              (41136 / 3125 : ℝ) * u ^ 2 * v + (224848 / 78125 : ℝ) * u ^ 3) := by ring
    have hdiff_nonneg : 0 ≤ Complex.normSq (2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2) -
        Complex.normSq (((2 * (1 / 5 : ℝ) ^ 2 - 4 * (1 / 5 : ℝ) + 1 : ℝ) : ℂ) * z ^ 2 -
          ((2 - 4 * (1 / 5 : ℝ) : ℝ) : ℂ) * z + 2) := by
      rw [hid, hpoly_eq]
      positivity
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdiff_nonneg
    nlinarith [norm_nonneg (2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2),
      norm_nonneg (((2 * (1 / 5 : ℝ) ^ 2 - 4 * (1 / 5 : ℝ) + 1 : ℝ) : ℂ) * z ^ 2 -
        ((2 - 4 * (1 / 5 : ℝ) : ℝ) : ℂ) * z + 2)]
  refine ⟨hspec_stab, fun hα0 hα1 b uExact u₀ hb ↦ ?_⟩
  have hmain := oneStep_rk_precondIter_err_bound sdirk2CondTableau (1 / 50) hP hdiag
    (fun lam hlam ↦ (hspec_stab lam hlam).1) (fun lam hlam ↦ (hspec_stab lam hlam).2)
    hα0 hα1 u₀ hb
  exact ⟨hmain.1, hmain.2.1⟩

/-- At `N_x = 100`, `Δt = 0.02 = 1 / 50`, and smaller viscosity `ν = 2 × 10⁻⁴`, the conditionally
stable method `sdirk2CondTableau` fails spectral stability at spatial Fourier mode `k = 25`
(`|R(Δt λ₂₅)| > 1`). -/
theorem sdirk2CondTableau_unstable_advectionDiffusion_100 :
    let A := (advectionDiffusionMatrix 100 (1 / 5000)).map Complex.ofReal
    ∃ lam ∈ spectrum ℂ A,
      1 < ‖sdirk2CondTableau.stabilityFunction (-((1 / 50 : ℝ) : ℂ) * lam)‖ := by
  dsimp only
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := 100) (1 / 5000)
  let lam := advectionDiffusionEigenvalue 100 (1 / 5000) ⟨25, by omega⟩
  refine ⟨lam, (mem_spectrum_iff_of_diagonalized hP hdiag).mpr ⟨⟨25, by omega⟩, rfl⟩, ?_⟩
  have hθ : 2 * Real.pi * ((25 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; ring
  have hlam : lam = (4 : ℂ) - 100 * Complex.I := by
    simp only [lam, advectionDiffusionEigenvalue_def]
    rw [hθ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num; ring
  let z : ℂ := ((1 / 50 : ℝ) : ℂ) * lam
  have hz_val : z = (2 / 25 : ℂ) - 2 * Complex.I := by
    rw [show z = ((1 / 50 : ℝ) : ℂ) * lam from rfl, hlam]; push_cast; ring
  have hz_ne : ((1 / 5 : ℝ) : ℂ) * z + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hz_val] at hre
    simp at hre
    norm_num at hre
  rw [neg_mul, show ((1 / 50 : ℝ) : ℂ) * lam = z from rfl, sdirk2CondTableau_def,
    sdirk2Tableau_stabilityFunction _ _ _ hz_ne, norm_div]
  have hden_ne : 2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 hz_ne)
  refine (one_lt_div (norm_pos_iff.mpr hden_ne)).mpr ?_
  have hden_sq :
      Complex.normSq (2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2) = 1388158564 / 244140625 := by
    rw [hz_val]
    simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hnum_sq : Complex.normSq
      (((2 * (1 / 5 : ℝ) ^ 2 - 4 * (1 / 5 : ℝ) + 1 : ℝ) : ℂ) * z ^ 2 -
        ((2 - 4 * (1 / 5 : ℝ) : ℝ) : ℂ) * z + 2) = 1453959284 / 244140625 := by
    rw [hz_val]
    simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    norm_num
  have hsq_lt : ‖2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2‖ ^ 2 <
      ‖(((2 * (1 / 5 : ℝ) ^ 2 - 4 * (1 / 5 : ℝ) + 1 : ℝ) : ℂ) * z ^ 2 -
        ((2 - 4 * (1 / 5 : ℝ) : ℝ) : ℂ) * z + 2)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hden_sq, hnum_sq]
    norm_num
  nlinarith [norm_nonneg (2 * (((1 / 5 : ℝ) : ℂ) * z + 1) ^ 2),
    norm_nonneg (((2 * (1 / 5 : ℝ) ^ 2 - 4 * (1 / 5 : ℝ) + 1 : ℝ) : ℂ) * z ^ 2 -
      ((2 - 4 * (1 / 5 : ℝ) : ℝ) : ℂ) * z + 2)]

/-- Because `sdirk3UncondTableau` is $A$-stable, for every `[NeZero N_x]`, viscosity `ν ≥ 0`,
step size `Δt ≥ 0`, and `0 ≤ α < 1`, the block `α`-circulant PinT iteration applied to the periodic
advection–diffusion matrix converges at rate `α / (1 - α)` (covering `N_x = 100, Δt = 0.02,
ν = 2 × 10⁻⁴`). -/
theorem sdirk3UncondTableau_advectionDiffusion_convergence {N_x N_t : ℕ} [NeZero N_x]
    {ν Δt α : ℝ} (hν : 0 ≤ ν) (hΔt : 0 ≤ Δt) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b uExact : Fin N_t × Fin N_x → ℂ} (u₀ : Fin N_t × Fin N_x → ℂ)
    (hb : oneStepAllAtOnce N_t
        (rkStabilityMatrix sdirk3UncondTableau Δt
          ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)) *ᵥ uExact = b) :
    IsUnit (oneStepPrecond N_t (α : ℂ)
        (rkStabilityMatrix sdirk3UncondTableau Δt
          ((advectionDiffusionMatrix N_x ν).map Complex.ofReal))) ∧
      (∀ k : ℕ, ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ (Matrix.posDFTMatrix N_x)⁻¹) *ᵥ
          (precondIter
            (oneStepAllAtOnce N_t (rkStabilityMatrix sdirk3UncondTableau Δt
              ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)))
            (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix sdirk3UncondTableau Δt
              ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)))
            b u₀ (k + 1) - uExact)‖ ≤
        (α / (1 - α)) *
          ‖((1 : Matrix (Fin N_t) (Fin N_t) ℂ) ⊗ₖ (Matrix.posDFTMatrix N_x)⁻¹) *ᵥ
            (precondIter
              (oneStepAllAtOnce N_t (rkStabilityMatrix sdirk3UncondTableau Δt
                ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)))
              (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix sdirk3UncondTableau Δt
                ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)))
              b u₀ k - uExact)‖) ∧
      (α < 1 / 2 → Filter.Tendsto (fun k : ℕ ↦ ‖precondIter
          (oneStepAllAtOnce N_t (rkStabilityMatrix sdirk3UncondTableau Δt
            ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)))
          (oneStepPrecond N_t (α : ℂ) (rkStabilityMatrix sdirk3UncondTableau Δt
            ((advectionDiffusionMatrix N_x ν).map Complex.ofReal)))
          b u₀ k - uExact‖) Filter.atTop (nhds 0)) := by
  obtain ⟨hP, hdiag⟩ := advectionDiffusionMatrix_diagonalization (N_x := N_x) ν
  have hspec := isRightHalfPlaneSpectrum_advectionDiffusionMatrix (N_x := N_x) hν
  have hmain := oneStep_rk_precondIter_err_bound_of_isAStable sdirk3UncondTableau_isAStable
    hΔt hP hdiag hspec hα0 hα1 u₀ hb
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2.2⟩

end SDIRKMethods

end Papers.arxiv_2102_04646
