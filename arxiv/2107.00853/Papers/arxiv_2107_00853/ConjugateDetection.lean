module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Stream Truncation and Conjugate Detection in Multi-User MIMO

Formalization of stream truncation, per-user and global Conjugate Detection, effective channel
reduction, and effective receiver noise covariance and proper complex Gaussian law, following
Section 2.1.3 (`\label{sec_ConjDet}`, lines 227–294) of Bobrov, Chinyaev, Kuznetsov, Lu,
Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Stream truncation**: `Papers.arxiv_2107_00853.truncSingVals` (`_def`, `_apply`, `_nonneg`,
  `_antitone`), `Papers.arxiv_2107_00853.truncSingMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.conjTranspose_truncSingMatrix`,
  `Papers.arxiv_2107_00853.truncLeftUnitary` (`_def`, `_apply_eq`, `_apply_ne`),
  `Papers.arxiv_2107_00853.conjTranspose_truncLeftUnitary`,
  `Papers.arxiv_2107_00853.truncRightSing` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.truncLeftUnitary_mul_conjTranspose`,
  `Papers.arxiv_2107_00853.truncLeftUnitary_mul_globalLeftUnitary_conjTranspose`,
  `Papers.arxiv_2107_00853.truncLeftUnitary_mul_globalSing_mul_globalRightSing`,
  `Papers.arxiv_2107_00853.truncRightSing_row_normSq_eq_one`,
  `Papers.arxiv_2107_00853.isUnit_truncSingMatrix_iff`,
  `Papers.arxiv_2107_00853.truncSingMatrix_inv_mul_self`,
  `Papers.arxiv_2107_00853.conjTranspose_truncSingMatrix_inv`.
- **Conjugate detection and channel reduction**:
  `Papers.arxiv_2107_00853.userConjDetector` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.conjDetector` (`_def`, `_eq_blockDiagonal'`, `_apply_eq`, `_apply_ne`),
  `Papers.arxiv_2107_00853.conjDetector_mul_channel`,
  `Papers.arxiv_2107_00853.mimoOutput_conjDetector`.
- **Effective noise distribution and covariance**:
  `Papers.arxiv_2107_00853.effectiveNoise` (`_def`, `_apply`, `_eq_inv_mul_trunc`),
  `Papers.arxiv_2107_00853.effectiveNoiseCov` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.posSemidef_effectiveNoiseCov`,
  `Papers.arxiv_2107_00853.conjDetector_cov_pushforward`,
  `Papers.arxiv_2107_00853.map_effectiveNoise_properComplexGaussianMeasure`,
  `Papers.arxiv_2107_00853.hasLaw_effectiveNoise_properComplexGaussianMeasure`,
  `Papers.arxiv_2107_00853.integral_effectiveNoise_mul_conj`.
- **Concrete 2-user witness verification**:
  `Papers.arxiv_2107_00853.witnessL_le_witnessR`,
  `Papers.arxiv_2107_00853.witness_conjDetector_mul_channel`,
  `Papers.arxiv_2107_00853.witness_conjDetector_cov_pushforward`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.1.3 (`\label{sec_ConjDet}`, lines 227–294):
- Stream truncation (`\widetilde{\bm S}_k`, `\widetilde{\bm U}_k`, `\widetilde{\bm V}_k`,
  lines 230–236): `truncSingVals`, `truncSingMatrix`, `truncLeftUnitary`, `truncRightSing`, and
  their algebraic identities.
- Conjugate Detection (`\eqref{Conjugate Detection}`, lines 243–246): `userConjDetector` and
  `conjDetector`.
- Effective channel and reduced system model (`\label{theorem_conj_det}`, `\eqref{model_conj}`,
  lines 248–264): `conjDetector_mul_channel` and `mimoOutput_conjDetector`.
- Effective noise distribution and covariance (`\label{cor_noise}`, lines 265–278):
  `effectiveNoise`, `effectiveNoiseCov`, `conjDetector_cov_pushforward`,
  `map_effectiveNoise_properComplexGaussianMeasure`,
  `hasLaw_effectiveNoise_properComplexGaussianMeasure`, and `integral_effectiveNoise_mul_conj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Stream truncation -/

section StreamTruncation

/-- Truncated per-user singular values retaining the first `L k` singular values for each user
`k`. -/
def truncSingVals {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (k : Fin K) (l : Fin (L k)) : ℝ :=
  s k (Fin.castLE (hLR k) l)

/-- Definitional equality for `truncSingVals`. -/
theorem truncSingVals_def {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) :
    truncSingVals s hLR = fun k l ↦ s k (Fin.castLE (hLR k) l) := rfl

/-- Entrywise evaluation of `truncSingVals`. -/
@[simp, grind =]
theorem truncSingVals_apply {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (k : Fin K) (l : Fin (L k)) :
    truncSingVals s hLR k l = s k (Fin.castLE (hLR k) l) := rfl

/-- Truncated global diagonal singular-value matrix `S̃ = diag(s̃₁, ..., s̃_K)`. -/
def truncSingMatrix {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ :=
  Matrix.diagonal fun kl ↦ (truncSingVals s hLR kl.1 kl.2 : ℂ)

/-- Definitional equality for `truncSingMatrix`. -/
theorem truncSingMatrix_def {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) :
    truncSingMatrix s hLR =
      Matrix.diagonal fun kl : Σ k, Fin (L k) ↦ (truncSingVals s hLR kl.1 kl.2 : ℂ) := rfl

/-- Entrywise evaluation of `truncSingMatrix`. -/
@[simp, grind =]
theorem truncSingMatrix_apply {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (kl₁ kl₂ : Σ k, Fin (L k)) :
    truncSingMatrix s hLR kl₁ kl₂ =
      if kl₁ = kl₂ then (s kl₁.1 (Fin.castLE (hLR kl₁.1) kl₁.2) : ℂ) else 0 :=
  Matrix.diagonal_apply _ kl₁ kl₂

/-- The real diagonal matrix `truncSingMatrix s hLR` is self-adjoint. -/
@[simp]
theorem conjTranspose_truncSingMatrix {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) :
    (truncSingMatrix s hLR)ᴴ = truncSingMatrix s hLR := by
  rw [truncSingMatrix_def, Matrix.diagonal_conjTranspose]
  simp

/-- Truncated block-diagonal left singular matrix `Ũ = bdiag(Ũ₁, ..., Ũ_K)` retaining the first
`L k` rows of `U k` for each user `k`. -/
def truncLeftUnitary {K : ℕ} {R L : Fin K → ℕ}
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k) :
    Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' fun k ↦ (U k).submatrix (Fin.castLE (hLR k)) id

/-- Definitional equality for `truncLeftUnitary`. -/
theorem truncLeftUnitary_def {K : ℕ} {R L : Fin K → ℕ}
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k) :
    truncLeftUnitary U hLR =
      Matrix.blockDiagonal' fun k ↦ (U k).submatrix (Fin.castLE (hLR k)) id := rfl

/-- Intra-user block entry of `truncLeftUnitary`. -/
@[simp, grind =]
theorem truncLeftUnitary_apply_eq {K : ℕ} {R L : Fin K → ℕ}
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (k : Fin K) (l : Fin (L k)) (r : Fin (R k)) :
    truncLeftUnitary U hLR ⟨k, l⟩ ⟨k, r⟩ = U k (Fin.castLE (hLR k) l) r :=
  Matrix.blockDiagonal'_apply_eq
    (fun k ↦ (U k).submatrix (Fin.castLE (hLR k)) id) k l r

/-- Off-diagonal user block entry of `truncLeftUnitary` vanishes. -/
@[simp, grind =]
theorem truncLeftUnitary_apply_ne {K : ℕ} {R L : Fin K → ℕ}
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    {k₁ k₂ : Fin K} (l : Fin (L k₁)) (r : Fin (R k₂)) (hk : k₁ ≠ k₂) :
    truncLeftUnitary U hLR ⟨k₁, l⟩ ⟨k₂, r⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne
    (fun k ↦ (U k).submatrix (Fin.castLE (hLR k)) id) l r hk

/-- Conjugate transpose of `truncLeftUnitary` is block-diagonal with column-truncated blocks
`(U k)ᴴ`. -/
@[simp]
theorem conjTranspose_truncLeftUnitary {K : ℕ} {R L : Fin K → ℕ}
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k) :
    (truncLeftUnitary U hLR)ᴴ =
      Matrix.blockDiagonal' fun k ↦ (U k)ᴴ.submatrix id (Fin.castLE (hLR k)) :=
  Matrix.blockDiagonal'_conjTranspose _

/-- Truncated row-stacked right singular matrix `Ṽ = [Ṽ₁; ...; Ṽ_K]` retaining the first `L k`
rows of `V k` for each user `k`. -/
def truncRightSing {K T : ℕ} {R L : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (hLR : ∀ k, L k ≤ R k) :
    Matrix (Σ k, Fin (L k)) (Fin T) ℂ :=
  Matrix.of fun ⟨k, l⟩ t ↦ V k (Fin.castLE (hLR k) l) t

/-- Definitional equality for `truncRightSing`. -/
theorem truncRightSing_def {K T : ℕ} {R L : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (hLR : ∀ k, L k ≤ R k) :
    truncRightSing V hLR = Matrix.of fun ⟨k, l⟩ t ↦ V k (Fin.castLE (hLR k) l) t := rfl

/-- Entrywise evaluation of `truncRightSing`. -/
@[simp, grind =]
theorem truncRightSing_apply {K T : ℕ} {R L : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (hLR : ∀ k, L k ≤ R k)
    (kl : Σ k, Fin (L k)) (t : Fin T) :
    truncRightSing V hLR kl t = V kl.1 (Fin.castLE (hLR kl.1) kl.2) t := rfl

/-- Truncated singular values remain nonnegative whenever the full singular values are
nonnegative. -/
theorem truncSingVals_nonneg {K : ℕ} {R L : Fin K → ℕ} {s : ∀ k, Fin (R k) → ℝ}
    (hLR : ∀ k, L k ≤ R k) (hs : ∀ k r, 0 ≤ s k r) (k : Fin K) (l : Fin (L k)) :
    0 ≤ truncSingVals s hLR k l :=
  hs k (Fin.castLE (hLR k) l)

/-- Truncated singular values remain antitone per user whenever the full singular values are
antitone per user. -/
theorem truncSingVals_antitone {K : ℕ} {R L : Fin K → ℕ} {s : ∀ k, Fin (R k) → ℝ}
    (hLR : ∀ k, L k ≤ R k) (hs : ∀ k, Antitone (s k)) (k : Fin K) :
    Antitone (truncSingVals s hLR k) :=
  fun _ _ hij ↦ hs k hij

/-- The truncated left singular matrix `Ũ` has orthonormal rows (`Ũ * Ũᴴ = 1`) whenever each
user matrix `U k` is unitary. -/
theorem truncLeftUnitary_mul_conjTranspose {K : ℕ} {R L : Fin K → ℕ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ} (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ) :
    truncLeftUnitary U hLR * (truncLeftUnitary U hLR)ᴴ = 1 := by
  rw [conjTranspose_truncLeftUnitary, truncLeftUnitary_def, ← Matrix.blockDiagonal'_mul]
  have hBlk : (fun k ↦ (U k).submatrix (Fin.castLE (hLR k)) id *
      (U k)ᴴ.submatrix id (Fin.castLE (hLR k))) =
      (1 : ∀ k, Matrix (Fin (L k)) (Fin (L k)) ℂ) := by
    ext k l₁ l₂
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Pi.one_apply, Matrix.one_apply]
    have hMul : ∑ r : Fin (R k), U k (Fin.castLE (hLR k) l₁) r *
        (U k)ᴴ r (Fin.castLE (hLR k) l₂) =
        (U k * (U k)ᴴ) (Fin.castLE (hLR k) l₁) (Fin.castLE (hLR k) l₂) := by
      rw [Matrix.mul_apply]
    rw [hMul, mul_conjTranspose_eq_one (hU k), Matrix.one_apply]
    simp only [(Fin.castLE_injective (hLR k)).eq_iff]
  rw [hBlk, Matrix.blockDiagonal'_one]

/-- Multiplying the truncated left singular matrix `Ũ` by the full adjoint `Uᴴ` projects onto the
first `L k` coordinates in each user block. -/
theorem truncLeftUnitary_mul_globalLeftUnitary_conjTranspose {K : ℕ} {R L : Fin K → ℕ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ} (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ) :
    truncLeftUnitary U hLR * (globalLeftUnitary U)ᴴ =
      Matrix.blockDiagonal' fun k ↦
        Matrix.of fun (l : Fin (L k)) (r : Fin (R k)) ↦
          if (Fin.castLE (hLR k) l : ℕ) = r then 1 else 0 := by
  rw [truncLeftUnitary_def, conjTranspose_globalLeftUnitary, globalLeftUnitary_def,
    ← Matrix.blockDiagonal'_mul]
  congr 1
  ext k l r
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  have hMul : ∑ r' : Fin (R k), U k (Fin.castLE (hLR k) l) r' * (U k)ᴴ r' r =
      (U k * (U k)ᴴ) (Fin.castLE (hLR k) l) r := by
    rw [Matrix.mul_apply]
  rw [hMul, mul_conjTranspose_eq_one (hU k), Matrix.one_apply]
  simp only [Fin.ext_iff]

/-- Stream-selection identity `Ũ * Uᴴ * S * V = S̃ * Ṽ` eliminating unused singular components. -/
theorem truncLeftUnitary_mul_globalSing_mul_globalRightSing {K T : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ} (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ) :
    truncLeftUnitary U hLR * (globalLeftUnitary U)ᴴ * globalSingMatrix s *
        rowStackChannel V =
      truncSingMatrix s hLR * truncRightSing V hLR := by
  rw [truncLeftUnitary_mul_globalLeftUnitary_conjTranspose hLR hU]
  set P : Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ :=
    Matrix.blockDiagonal' fun k ↦
      Matrix.of fun (l : Fin (L k)) (r : Fin (R k)) ↦
        if (Fin.castLE (hLR k) l : ℕ) = r then 1 else 0
  have hPS : ∀ (k : Fin K) (l : Fin (L k)) (kr : Σ j, Fin (R j)),
      (P * globalSingMatrix s) ⟨k, l⟩ kr =
        if kr = (⟨k, Fin.castLE (hLR k) l⟩ : Σ j, Fin (R j)) then
          (s k (Fin.castLE (hLR k) l) : ℂ)
        else 0 := by
    intro k l ⟨k', r⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨k', r⟩ : Σ j, Fin (R j))
      (fun kr'' hne ↦ by
        rw [globalSingMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero])]
    rw [globalSingMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    obtain rfl | hk := eq_or_ne k k'
    · simp only [P, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply, Fin.val_castLE,
        Sigma.mk.inj_iff, heq_eq_eq, true_and]
      split_ifs with h1 h2 h2
      · rw [one_mul, ← h2]
      · exact absurd (Fin.ext h1.symm) h2
      · exact absurd (congrArg Fin.val h2.symm) h1
      · rw [zero_mul]
    · have hP0 : P ⟨k, l⟩ ⟨k', r⟩ = 0 :=
        Matrix.blockDiagonal'_apply_ne
          (fun j ↦ Matrix.of fun (l : Fin (L j)) (r : Fin (R j)) ↦
            if (Fin.castLE (hLR j) l : ℕ) = r then (1 : ℂ) else 0) l r hk
      have hne : (⟨k', r⟩ : Σ j, Fin (R j)) ≠ ⟨k, Fin.castLE (hLR k) l⟩ := by
        intro h
        exact hk (Sigma.mk.inj_iff.mp h).1.symm
      rw [hP0, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  ext ⟨k, l⟩ t
  rw [Matrix.mul_apply]
  simp_rw [hPS k l]
  rw [Fintype.sum_eq_single (⟨k, Fin.castLE (hLR k) l⟩ : Σ j, Fin (R j))
    (fun kr hne ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul])]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rowStackChannel_apply, Matrix.mul_apply,
    Fintype.sum_eq_single (⟨k, l⟩ : Σ j, Fin (L j))
      (fun kl' hne ↦ by
        rw [truncSingMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), zero_mul])]
  rw [truncSingMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), truncRightSing_apply]

/-- Every row of the truncated right singular matrix `truncRightSing V hLR` has unit Euclidean
norm squared under per-user reduced SVD. -/
theorem truncRightSing_row_normSq_eq_one {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (kl : Σ k, Fin (L k)) :
    ∑ t : Fin T, Complex.normSq (truncRightSing V hLR kl t) = 1 := by
  simpa only [truncRightSing_apply] using
    (hSVD kl.1).row_normSq_eq_one (Fin.castLE (hLR kl.1) kl.2)

/-- The truncated singular-value matrix `truncSingMatrix s hLR` is invertible iff every retained
singular value is nonzero. -/
@[simp]
theorem isUnit_truncSingMatrix_iff {K : ℕ} {R L : Fin K → ℕ}
    (s : ∀ k, Fin (R k) → ℝ) (hLR : ∀ k, L k ≤ R k) :
    IsUnit (truncSingMatrix s hLR) ↔ ∀ k l, truncSingVals s hLR k l ≠ 0 := by
  rw [truncSingMatrix_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp [Sigma.forall]

/-- Left inverse identity `(S̃)⁻¹ * S̃ = 1` when all retained singular values are nonzero. -/
theorem truncSingMatrix_inv_mul_self {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} (hLR : ∀ k, L k ≤ R k)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    (truncSingMatrix s hLR)⁻¹ * truncSingMatrix s hLR = 1 := by
  obtain ⟨u, hu⟩ := (isUnit_truncSingMatrix_iff s hLR).mpr hs
  rw [← hu, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The inverse of `truncSingMatrix s hLR` is self-adjoint when all retained singular values are
nonzero. -/
theorem conjTranspose_truncSingMatrix_inv {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} (hLR : ∀ k, L k ≤ R k)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    (truncSingMatrix s hLR)⁻¹ᴴ = (truncSingMatrix s hLR)⁻¹ := by
  obtain ⟨u, hu⟩ := (isUnit_truncSingMatrix_iff s hLR).mpr hs
  rw [← hu, Matrix.conjTranspose_nonsing_inv, hu, conjTranspose_truncSingMatrix]

end StreamTruncation

/-! ### Conjugate detection and effective channel reduction -/

section ConjugateDetection

/-- Per-user Conjugate Detection matrix `G_k^C = S̃_k⁻¹ Ũ_k` of size `l × r`. -/
noncomputable def userConjDetector {r l : ℕ} (sk : Fin r → ℝ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (hk : l ≤ r) : Matrix (Fin l) (Fin r) ℂ :=
  (Matrix.diagonal fun i : Fin l ↦ ((sk (Fin.castLE hk i) : ℂ))⁻¹) *
    (Uk.submatrix (Fin.castLE hk) id)

/-- Definitional equality for `userConjDetector`. -/
theorem userConjDetector_def {r l : ℕ} (sk : Fin r → ℝ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (hk : l ≤ r) :
    userConjDetector sk Uk hk =
      (Matrix.diagonal fun i : Fin l ↦ ((sk (Fin.castLE hk i) : ℂ))⁻¹) *
        (Uk.submatrix (Fin.castLE hk) id) := rfl

/-- Entrywise evaluation of `userConjDetector`. -/
@[simp, grind =]
theorem userConjDetector_apply {r l : ℕ} (sk : Fin r → ℝ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (hk : l ≤ r) (i : Fin l) (j : Fin r) :
    userConjDetector sk Uk hk i j =
      ((sk (Fin.castLE hk i) : ℂ))⁻¹ * Uk (Fin.castLE hk i) j := by
  rw [userConjDetector_def, Matrix.diagonal_mul]
  rfl

/-- Global Conjugate Detection matrix `G^C = S̃⁻¹ Ũ` across all users. -/
noncomputable def conjDetector {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k) :
    Matrix (Σ k, Fin (L k)) (Σ k, Fin (R k)) ℂ :=
  (truncSingMatrix s hLR)⁻¹ * truncLeftUnitary U hLR

/-- Definitional equality for `conjDetector`. -/
theorem conjDetector_def {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k) :
    conjDetector s U hLR = (truncSingMatrix s hLR)⁻¹ * truncLeftUnitary U hLR := rfl

private lemma inv_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (d : n → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  obtain ⟨u, rfl⟩ := Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (hd i)
  rw [Matrix.inv_diagonal, Ring.inverse_unit]
  congr 1
  ext i
  exact eq_inv_of_mul_eq_one_right (congr_fun u.mul_inv i)

/-- Global Conjugate Detection is block-diagonal with per-user blocks `G_k^C = S̃_k⁻¹ Ũ_k` when
all retained singular values are nonzero. -/
theorem conjDetector_eq_blockDiagonal' {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    conjDetector s U hLR =
      Matrix.blockDiagonal' fun k ↦ userConjDetector (s k) (U k) (hLR k) := by
  rw [conjDetector_def, truncSingMatrix_def,
    inv_diagonal_of_ne_zero (fun kl : Σ k, Fin (L k) ↦ (truncSingVals s hLR kl.1 kl.2 : ℂ))
      (fun kl ↦ Complex.ofReal_ne_zero.mpr (hs kl.1 kl.2)),
    truncLeftUnitary_def]
  have hInv : (Matrix.diagonal fun kl : Σ k, Fin (L k) ↦
      (truncSingVals s hLR kl.1 kl.2 : ℂ)⁻¹) =
      Matrix.blockDiagonal' fun k ↦
        Matrix.diagonal fun l : Fin (L k) ↦ ((s k (Fin.castLE (hLR k) l) : ℂ))⁻¹ := by
    rw [Matrix.blockDiagonal'_diagonal]
    rfl
  rw [hInv, ← Matrix.blockDiagonal'_mul]
  rfl

/-- Intra-user block entry of `conjDetector` when all retained singular values are nonzero. -/
@[simp, grind =]
theorem conjDetector_apply_eq {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (hs : ∀ k l, s k (Fin.castLE (hLR k) l) ≠ 0)
    (k : Fin K) (l : Fin (L k)) (r : Fin (R k)) :
    conjDetector s U hLR ⟨k, l⟩ ⟨k, r⟩ =
      ((s k (Fin.castLE (hLR k) l) : ℂ))⁻¹ * U k (Fin.castLE (hLR k) l) r := by
  rw [conjDetector_eq_blockDiagonal' s U hLR hs, Matrix.blockDiagonal'_apply_eq,
    userConjDetector_apply]

/-- Off-diagonal user block entry of `conjDetector` vanishes. -/
@[simp, grind =]
theorem conjDetector_apply_ne {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    {k₁ k₂ : Fin K} (l : Fin (L k₁)) (r : Fin (R k₂)) (hk : k₁ ≠ k₂) :
    conjDetector s U hLR ⟨k₁, l⟩ ⟨k₂, r⟩ = 0 := by
  rw [conjDetector_def, truncSingMatrix_def, Matrix.inv_diagonal, truncLeftUnitary_def,
    Matrix.mul_apply, Fintype.sum_eq_zero]
  intro kl
  obtain rfl | hk' := eq_or_ne kl.1 k₂
  · rw [Matrix.diagonal_apply_ne _ (fun h ↦ hk (congrArg Sigma.fst h)), zero_mul]
  · rw [Matrix.blockDiagonal'_apply_ne
      (fun k ↦ (U k).submatrix (Fin.castLE (hLR k)) id) kl.2 r hk', mul_zero]

/-- Conjugate Detection cancels the left singular and singular-value factors of the channel,
yielding `G^C H = Ṽ`. -/
theorem conjDetector_mul_channel {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    conjDetector s U hLR * rowStackChannel H = truncRightSing V hLR := by
  have hDecomp := (mainChannelDecomposition hSVD).1
  have hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ :=
    fun k ↦ (isUserReducedSVD_iff _ _ _ _).mp (hSVD k) |>.1
  calc conjDetector s U hLR * rowStackChannel H
      = ((truncSingMatrix s hLR)⁻¹ * truncLeftUnitary U hLR) *
          ((globalLeftUnitary U)ᴴ * globalSingMatrix s * rowStackChannel V) := by
          rw [conjDetector_def, hDecomp]
    _ = (truncSingMatrix s hLR)⁻¹ *
          (truncLeftUnitary U hLR * (globalLeftUnitary U)ᴴ * globalSingMatrix s *
            rowStackChannel V) := by
          simp only [Matrix.mul_assoc]
    _ = (truncSingMatrix s hLR)⁻¹ * (truncSingMatrix s hLR * truncRightSing V hLR) := by
          rw [truncLeftUnitary_mul_globalSing_mul_globalRightSing hLR hU]
    _ = ((truncSingMatrix s hLR)⁻¹ * truncSingMatrix s hLR) * truncRightSing V hLR := by
          rw [Matrix.mul_assoc]
    _ = (1 : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ) * truncRightSing V hLR := by
          rw [truncSingMatrix_inv_mul_self hLR hs]
    _ = truncRightSing V hLR := Matrix.one_mul _

/-- Under Conjugate Detection, the multi-user MIMO system output reduces to
`r = Ṽ W x + S̃⁻¹ Ũ n`. -/
theorem mimoOutput_conjDetector {K T : ℕ} {R L : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0)
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (x : (Σ k, Fin (L k)) → ℂ) (n : (Σ k, Fin (R k)) → ℂ) :
    mimoOutput (conjDetector s U hLR) (rowStackChannel H) W x n =
      truncRightSing V hLR *ᵥ (W *ᵥ x) +
        (truncSingMatrix s hLR)⁻¹ *ᵥ (truncLeftUnitary U hLR *ᵥ n) := by
  rw [mimoOutput_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    conjDetector_mul_channel hLR hSVD hs, conjDetector_def, ← Matrix.mulVec_mulVec]

end ConjugateDetection

/-! ### Effective noise distribution and covariance -/

section EffectiveNoise

/-- Effective receiver noise vector `ñ = G^C n = S̃⁻¹ Ũ n` induced by Conjugate Detection. -/
noncomputable def effectiveNoise {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (n : (Σ k, Fin (R k)) → ℂ) : (Σ k, Fin (L k)) → ℂ :=
  conjDetector s U hLR *ᵥ n

/-- Definitional equality for `effectiveNoise`. -/
theorem effectiveNoise_def {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (n : (Σ k, Fin (R k)) → ℂ) :
    effectiveNoise s U hLR n = conjDetector s U hLR *ᵥ n := rfl

/-- Coordinate evaluation of `effectiveNoise`. -/
@[simp, grind =]
theorem effectiveNoise_apply {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (n : (Σ k, Fin (R k)) → ℂ) (kl : Σ k, Fin (L k)) :
    effectiveNoise s U hLR n kl = (conjDetector s U hLR *ᵥ n) kl := rfl

/-- Factorized representation `ñ = S̃⁻¹ (Ũ n)` of the effective noise vector. -/
theorem effectiveNoise_eq_inv_mul_trunc {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ) (hLR : ∀ k, L k ≤ R k)
    (n : (Σ k, Fin (R k)) → ℂ) :
    effectiveNoise s U hLR n =
      (truncSingMatrix s hLR)⁻¹ *ᵥ (truncLeftUnitary U hLR *ᵥ n) := by
  rw [effectiveNoise_def, conjDetector_def, Matrix.mulVec_mulVec]

/-- Effective noise covariance matrix `σ² S̃⁻²` under Conjugate Detection. -/
noncomputable def effectiveNoiseCov {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (σ : ℝ) : Matrix (Σ k, Fin (L k)) (Σ k, Fin (L k)) ℂ :=
  ((σ ^ 2 : ℝ) : ℂ) • ((truncSingMatrix s hLR) ^ 2)⁻¹

/-- Definitional equality for `effectiveNoiseCov`. -/
theorem effectiveNoiseCov_def {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (σ : ℝ) :
    effectiveNoiseCov s hLR σ = ((σ ^ 2 : ℝ) : ℂ) • ((truncSingMatrix s hLR) ^ 2)⁻¹ := rfl

private lemma effectiveNoiseCov_eq_diagonal {K : ℕ} {R L : Fin K → ℕ}
    (s : ∀ k, Fin (R k) → ℝ) (hLR : ∀ k, L k ≤ R k) (σ : ℝ)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) :
    effectiveNoiseCov s hLR σ =
      Matrix.diagonal fun kl : Σ k, Fin (L k) ↦
        ((σ ^ 2 : ℝ) : ℂ) * ((s kl.1 (Fin.castLE (hLR kl.1) kl.2) : ℂ) ^ 2)⁻¹ := by
  rw [effectiveNoiseCov_def, truncSingMatrix_def,
    sq (Matrix.diagonal fun kl : Σ k, Fin (L k) ↦ (truncSingVals s hLR kl.1 kl.2 : ℂ)),
    Matrix.diagonal_mul_diagonal,
    inv_diagonal_of_ne_zero
      (fun kl : Σ k, Fin (L k) ↦
        (truncSingVals s hLR kl.1 kl.2 : ℂ) * (truncSingVals s hLR kl.1 kl.2 : ℂ))
      (fun kl ↦ mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (hs kl.1 kl.2))
        (Complex.ofReal_ne_zero.mpr (hs kl.1 kl.2))),
    ← Matrix.diagonal_smul]
  congr 1
  ext kl
  simp [sq]

/-- Entrywise evaluation of `effectiveNoiseCov` when all retained singular values are nonzero. -/
@[simp, grind =]
theorem effectiveNoiseCov_apply {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (hs : ∀ k l, s k (Fin.castLE (hLR k) l) ≠ 0)
    (σ : ℝ) (kl₁ kl₂ : Σ k, Fin (L k)) :
    effectiveNoiseCov s hLR σ kl₁ kl₂ =
      if kl₁ = kl₂ then
        ((σ ^ 2 : ℝ) : ℂ) * ((s kl₁.1 (Fin.castLE (hLR kl₁.1) kl₁.2) : ℂ) ^ 2)⁻¹
      else 0 := by
  rw [effectiveNoiseCov_eq_diagonal s hLR σ hs, Matrix.diagonal_apply]

/-- The effective noise covariance matrix `σ² S̃⁻²` is Hermitian positive semidefinite. -/
theorem posSemidef_effectiveNoiseCov {K : ℕ} {R L : Fin K → ℕ} (s : ∀ k, Fin (R k) → ℝ)
    (hLR : ∀ k, L k ≤ R k) (σ : ℝ) :
    (effectiveNoiseCov s hLR σ).PosSemidef := by
  by_cases hs : ∀ k l, truncSingVals s hLR k l ≠ 0
  · rw [effectiveNoiseCov_eq_diagonal s hLR σ hs, Matrix.posSemidef_diagonal_iff]
    intro kl
    have hnn : 0 ≤ σ ^ 2 * (s kl.1 (Fin.castLE (hLR kl.1) kl.2) ^ 2)⁻¹ := by positivity
    simpa using Complex.zero_le_real.mpr hnn
  · have hNotUnit : ¬ IsUnit ((truncSingMatrix s hLR) ^ 2) := by
      intro hPow
      exact hs ((isUnit_truncSingMatrix_iff s hLR).mp
        ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hPow))
    have hNotDet : ¬ IsUnit ((truncSingMatrix s hLR) ^ 2).det :=
      fun hDet ↦ hNotUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hDet)
    rw [effectiveNoiseCov_def, Matrix.nonsing_inv_apply_not_isUnit _ hNotDet, smul_zero]
    exact Matrix.PosSemidef.zero

/-- Covariance pushforward `G^C (σ² I_R) (G^C)ᴴ = σ² S̃⁻²` under Conjugate Detection. -/
theorem conjDetector_cov_pushforward {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) (σ : ℝ) :
    conjDetector s U hLR *
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Σ k, Fin (R k)) (Σ k, Fin (R k)) ℂ)) *
        (conjDetector s U hLR)ᴴ =
      effectiveNoiseCov s hLR σ := by
  calc conjDetector s U hLR *
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Σ k, Fin (R k)) (Σ k, Fin (R k)) ℂ)) *
        (conjDetector s U hLR)ᴴ
      = ((σ ^ 2 : ℝ) : ℂ) •
          (conjDetector s U hLR * (1 : Matrix (Σ k, Fin (R k)) (Σ k, Fin (R k)) ℂ) *
            (conjDetector s U hLR)ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((σ ^ 2 : ℝ) : ℂ) • (conjDetector s U hLR * (conjDetector s U hLR)ᴴ) := by
          rw [Matrix.mul_one]
    _ = ((σ ^ 2 : ℝ) : ℂ) •
          (((truncSingMatrix s hLR)⁻¹ * truncLeftUnitary U hLR) *
            ((truncLeftUnitary U hLR)ᴴ * (truncSingMatrix s hLR)⁻¹ᴴ)) := by
          rw [conjDetector_def, Matrix.conjTranspose_mul]
    _ = ((σ ^ 2 : ℝ) : ℂ) •
          ((truncSingMatrix s hLR)⁻¹ *
            (truncLeftUnitary U hLR * (truncLeftUnitary U hLR)ᴴ) *
            (truncSingMatrix s hLR)⁻¹) := by
          rw [conjTranspose_truncSingMatrix_inv hLR hs]
          simp only [Matrix.mul_assoc]
    _ = ((σ ^ 2 : ℝ) : ℂ) •
          ((truncSingMatrix s hLR)⁻¹ * 1 * (truncSingMatrix s hLR)⁻¹) := by
          rw [truncLeftUnitary_mul_conjTranspose hLR hU]
    _ = ((σ ^ 2 : ℝ) : ℂ) • ((truncSingMatrix s hLR)⁻¹ * (truncSingMatrix s hLR)⁻¹) := by
          rw [Matrix.mul_one]
    _ = ((σ ^ 2 : ℝ) : ℂ) • ((truncSingMatrix s hLR) ^ 2)⁻¹ := by
          rw [sq (truncSingMatrix s hLR), Matrix.mul_inv_rev]
    _ = effectiveNoiseCov s hLR σ := rfl

private lemma posSemidef_isoNoiseCov {K : ℕ} (R : Fin K → ℕ) (σ : ℝ) :
    (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Σ k, Fin (R k)) (Σ k, Fin (R k)) ℂ)).PosSemidef := by
  have hnn : (0 : ℂ) ≤ ((σ ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (sq_nonneg σ)
  simpa using (Matrix.PosSemidef.one (n := Σ k, Fin (R k)) (R := ℂ)).smul hnn

/-- Pushing forward a centered isotropic proper complex Gaussian noise law `CN(0, σ² I_R)`
through `effectiveNoise s U hLR` produces `CN(0, σ² S̃⁻²)`. -/
theorem map_effectiveNoise_properComplexGaussianMeasure {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) (σ : ℝ) :
    Measure.map (effectiveNoise s U hLR)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) =
      TauCeti.Probability.properComplexGaussianMeasure 0 (effectiveNoiseCov s hLR σ) := by
  have hMap : (fun z ↦ conjDetector s U hLR *ᵥ z + 0) = effectiveNoise s U hLR := by
    ext z kl
    simp
  have hAff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : (Σ k, Fin (R k)) → ℂ) (posSemidef_isoNoiseCov R σ) (conjDetector s U hLR) 0
  rwa [hMap, Matrix.mulVec_zero, add_zero, conjDetector_cov_pushforward hLR hU hs σ] at hAff

/-- If a random noise vector `n` has law `CN(0, σ² I_R)`, then the effective noise
`effectiveNoise s U hLR ∘ n` has law `CN(0, σ² S̃⁻²)`. -/
theorem hasLaw_effectiveNoise_properComplexGaussianMeasure {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) (σ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : Ω → (Σ k, Fin (R k)) → ℂ}
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ effectiveNoise s U hLR (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (effectiveNoiseCov s hLR σ)) P := by
  have hAff := hn.affine_properComplexGaussianMeasure
    (posSemidef_isoNoiseCov R σ) (conjDetector s U hLR) 0
  simpa only [effectiveNoise_def, Matrix.mulVec_zero, add_zero,
    conjDetector_cov_pushforward hLR hU hs σ] using hAff

/-- Second-moment identity `E[ñ_i conj(ñ_j)] = (σ² S̃⁻²)_{i,j}` for effective noise under
`CN(0, σ² I_R)`. -/
theorem integral_effectiveNoise_mul_conj {K : ℕ} {R L : Fin K → ℕ}
    {s : ∀ k, Fin (R k) → ℝ} {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ)
    (hs : ∀ k l, truncSingVals s hLR k l ≠ 0) (σ : ℝ)
    (i j : Σ k, Fin (L k)) :
    ∫ n, effectiveNoise s U hLR n i * star (effectiveNoise s U hLR n j)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1) =
      effectiveNoiseCov s hLR σ i j := by
  have hMom := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : (Σ k, Fin (L k)) → ℂ) (posSemidef_effectiveNoiseCov s hLR σ) i j
  simp only [Pi.zero_apply, sub_zero] at hMom
  rw [← map_effectiveNoise_properComplexGaussianMeasure hLR hU hs σ] at hMom
  have hMeas : Measurable (effectiveNoise s U hLR) := by
    have hFun : effectiveNoise s U hLR = fun n ↦ conjDetector s U hLR *ᵥ n := rfl
    rw [hFun]
    fun_prop
  rwa [integral_map hMeas.aemeasurable (by fun_prop)] at hMom

end EffectiveNoise

/-! ### Concrete 2-user witness verification -/

section Witness

/-- Stream-count dominance `witnessL k ≤ witnessR k` for the 2-user concrete witness. -/
theorem witnessL_le_witnessR : ∀ k : Fin 2, witnessL k ≤ witnessR k := by
  intro k
  fin_cases k <;> decide

private lemma witness_truncSingVals_ne_zero :
    ∀ (k : Fin 2) (l : Fin (witnessL k)),
      truncSingVals witnessSing witnessL_le_witnessR k l ≠ 0 := by
  intro k l
  fin_cases k <;> fin_cases l
  · change witnessSing 0 0 ≠ 0
    norm_num
  · change witnessSing 1 0 ≠ 0
    norm_num

/-- Conjugate detection instantiated on the concrete 2-user witness eliminates inter-user
interference and recovers the truncated right singular matrix. -/
theorem witness_conjDetector_mul_channel :
    conjDetector witnessSing witnessU witnessL_le_witnessR * rowStackChannel witnessH =
      truncRightSing witnessV witnessL_le_witnessR :=
  conjDetector_mul_channel witnessL_le_witnessR witness_isUserReducedSVD
    witness_truncSingVals_ne_zero

/-- Covariance pushforward under Conjugate Detection instantiated on the concrete 2-user
witness. -/
theorem witness_conjDetector_cov_pushforward (σ : ℝ) :
    conjDetector witnessSing witnessU witnessL_le_witnessR *
        (((σ ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Σ k, Fin (witnessR k)) (Σ k, Fin (witnessR k)) ℂ)) *
        (conjDetector witnessSing witnessU witnessL_le_witnessR)ᴴ =
      effectiveNoiseCov witnessSing witnessL_le_witnessR σ :=
  conjDetector_cov_pushforward witnessL_le_witnessR
    (fun k ↦ (isUserReducedSVD_iff _ _ _ _).mp (witness_isUserReducedSVD k) |>.1)
    witness_truncSingVals_ne_zero σ

end Witness

end Papers.arxiv_2107_00853
