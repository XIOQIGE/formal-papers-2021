module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.FairRiFe.Construction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Rank-One Extraction and Gaussian Randomization Covariance Factorization

This module formalizes under standard Lean axioms the spectral rank-one eigenvector projection,
unit-modulus passive RIS phase projection, Hermitian positive semidefinite square-root covariance
factorization for Gaussian randomization, and inverse path-loss monotonicity of Fair-RiFe weights.

## Main declarations

- `Papers.arxiv_2105_03636.topEigenIndex`,
  `Papers.arxiv_2105_03636.spectralRankOneVec`,
  `Papers.arxiv_2105_03636.vecMulVec_spectralRankOneVec_eq_of_rank_le_one`,
  `Papers.arxiv_2105_03636.isPassiveRISVec_spectralRankOneVec_of_rank_le_one`: principal
  eigenvector rank-one approximant, exact outer-product reconstruction when rank is at most $1$,
  and passive RIS feasibility under unit-bounded diagonals.
- `Papers.arxiv_2105_03636.unitModulusPhaseProj`,
  `Papers.arxiv_2105_03636.principalEigenRISVec`,
  `Papers.arxiv_2105_03636.isPassiveRISVec_principalEigenRISVec`,
  `Papers.arxiv_2105_03636.vecMulVec_principalEigenRISVec_eq_of_rank_le_one`: entrywise
  unit-modulus projection, passive-disc-projected principal-eigenvector RIS vector, universal
  passive RIS feasibility, and rank-one recovery.
- `Papers.arxiv_2105_03636.posSemidefSqrt`,
  `Papers.arxiv_2105_03636.posSemidefSqrt_mul_conjTranspose`,
  `Papers.arxiv_2105_03636.exists_mul_conjTranspose_eq_of_posSemidef`,
  `Papers.arxiv_2105_03636.mul_one_mul_conjTranspose`,
  `Papers.arxiv_2105_03636.vecMulVec_mulVec_conjTranspose`,
  `Papers.arxiv_2105_03636.gaussianRandRISVec`,
  `Papers.arxiv_2105_03636.isPassiveRISVec_gaussianRandRISVec`: Hermitian square-root covariance
  factorization and passive RIS extraction from Gaussian randomization samples.
- `Papers.arxiv_2105_03636.fairWeight_le_fairWeight_iff_beta2`: equivalence between Fair-RiFe
  weight ordering and inverse RIS-to-target channel power gain ordering.

## Source correspondence

- Section IV.B (``, Algorithm `\ref{alg:FD_Alg}`): rank-one
  projection via eigenvalue decomposition and Gaussian randomization (`spectralRankOneVec`,
  `principalEigenRISVec`, `unitModulusPhaseProj`, `posSemidefSqrt`,
  `exists_mul_conjTranspose_eq_of_posSemidef`, `mul_one_mul_conjTranspose`).
- Section V (``, `\eqref{eq:lambda_i}`): Fair-RiFe distance-weight
  ordering versus RIS-to-target path-loss gain `beta2` (`fairWeight_le_fairWeight_iff_beta2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open Matrix
open scoped Real NNReal ComplexOrder

/-! ### 1. Spectral rank-one projection and Gaussian randomization covariance factorization -/

section RankOneExtraction

/-- Index in `Fin N` corresponding via `Matrix.IsHermitian.eigenvalues` to the largest sorted
eigenvalue index `0`. -/
def topEigenIndex (N : ℕ) [NeZero N] : Fin N :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
    (Fin.cast (Fintype.card_fin N).symm 0)

/-- The unordered eigenvalue at `topEigenIndex N` equals the largest sorted eigenvalue
`hH.eigenvalues₀` at index `0`. -/
theorem eigenvalues_topEigenIndex {N : ℕ} [NeZero N] {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) :
    hH.eigenvalues (topEigenIndex N) =
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm 0) := by
  simp [Matrix.IsHermitian.eigenvalues, topEigenIndex]

/-- Spectral rank-one approximant $\sqrt{\max(0, \lambda_{\max}(\overline{\boldsymbol{\Theta}}))}
\boldsymbol{u}_1$ built from the largest eigenvalue and associated unit eigenvector of a Hermitian
matrix $\overline{\boldsymbol{\Theta}}$. -/
def spectralRankOneVec {N : ℕ} [NeZero N] {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) : Fin N → ℂ :=
  fun k ↦
    (Real.sqrt (max 0 (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm 0))) : ℂ) *
      hH.eigenvectorBasis (topEigenIndex N) k

/-- Unfolding identity for `spectralRankOneVec`. -/
theorem spectralRankOneVec_def {N : ℕ} [NeZero N] {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) (k : Fin N) :
    spectralRankOneVec hH k =
      (Real.sqrt (max 0 (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm 0))) : ℂ) *
        hH.eigenvectorBasis (topEigenIndex N) k := by
  rfl

/-- `spectralRankOneVec hH` is an eigenvector of `ΘBar` associated with its largest eigenvalue. -/
theorem mulVec_spectralRankOneVec {N : ℕ} [NeZero N] {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) :
    ΘBar *ᵥ spectralRankOneVec hH =
      (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm 0) : ℂ) • spectralRankOneVec hH := by
  have hsmul : spectralRankOneVec hH =
      (Real.sqrt (max 0 (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm 0))) : ℂ) •
        ⇑(hH.eigenvectorBasis (topEigenIndex N)) := by
    ext k
    rfl
  rw [hsmul, Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis, eigenvalues_topEigenIndex]
  ext k
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- Spectral rank-one outer-product expansion of any Hermitian complex matrix. -/
theorem isHermitian_eq_sum_eigenvalues_vecMulVec {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) :
    ΘBar = ∑ j : Fin N, (hH.eigenvalues j : ℂ) •
      Matrix.vecMulVec (⇑(hH.eigenvectorBasis j)) (star ⇑(hH.eigenvectorBasis j)) := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  ext k ℓ
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (hH.eigenvectorBasis j).ofLp k * (hH.eigenvalues j : ℂ) *
      star ((hH.eigenvectorBasis j).ofLp ℓ) =
    (hH.eigenvalues j : ℂ) *
      ((hH.eigenvectorBasis j).ofLp k * star ((hH.eigenvectorBasis j).ofLp ℓ))
  ring

/-- Exact rank-one recovery: for any positive semidefinite matrix $\overline{\boldsymbol{\Theta}}$
with $\mathrm{rank}(\overline{\boldsymbol{\Theta}}) \le 1$, the outer product of
`spectralRankOneVec` reconstructs $\overline{\boldsymbol{\Theta}}$ identically. -/
theorem vecMulVec_spectralRankOneVec_eq_of_rank_le_one {N : ℕ} [NeZero N]
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) (hrank : ΘBar.rank ≤ 1) :
    Matrix.vecMulVec (spectralRankOneVec hPSD.isHermitian)
      (star (spectralRankOneVec hPSD.isHermitian)) = ΘBar := by
  let hH := hPSD.isHermitian
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let m₀ : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm 0
  have heig_other : ∀ j : Fin N, j ≠ topEigenIndex N → hH.eigenvalues j = 0 := by
    intro j hj_ne
    by_contra hj_nz
    have hj_pos : 0 < hH.eigenvalues j :=
      lt_of_le_of_ne (hPSD.eigenvalues_nonneg j) (Ne.symm hj_nz)
    have hm₀_le : m₀ ≤ e.symm j := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.zero_le _
    have htop_ge : hH.eigenvalues j ≤ hH.eigenvalues (topEigenIndex N) := by
      rw [eigenvalues_topEigenIndex]
      exact hH.eigenvalues₀_antitone hm₀_le
    have htop_nz : hH.eigenvalues (topEigenIndex N) ≠ 0 := (hj_pos.trans_le htop_ge).ne'
    have hcard_gt : 1 < Fintype.card {i : Fin N // hH.eigenvalues i ≠ 0} := by
      rw [Fintype.one_lt_card_iff]
      exact ⟨⟨topEigenIndex N, htop_nz⟩, ⟨j, hj_nz⟩,
        fun heq ↦ hj_ne (congrArg Subtype.val heq).symm⟩
    have hcard_eq : ΘBar.rank = Fintype.card {i : Fin N // hH.eigenvalues i ≠ 0} :=
      hH.rank_eq_card_non_zero_eigs
    omega
  have hsingle :
      ΘBar = (hH.eigenvalues (topEigenIndex N) : ℂ) •
        Matrix.vecMulVec (⇑(hH.eigenvectorBasis (topEigenIndex N)))
          (star ⇑(hH.eigenvectorBasis (topEigenIndex N))) := by
    conv_lhs => rw [isHermitian_eq_sum_eigenvalues_vecMulVec hH]
    exact Finset.sum_eq_single (topEigenIndex N)
      (fun j _ hj ↦ by simp [heig_other j hj])
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
  have hnonneg : 0 ≤ hH.eigenvalues₀ m₀ := by
    rw [← eigenvalues_topEigenIndex]
    exact hPSD.eigenvalues_nonneg (topEigenIndex N)
  ext k ℓ
  conv_rhs => rw [hsingle]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, spectralRankOneVec_def, Matrix.smul_apply,
    smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal, eigenvalues_topEigenIndex]
  have hsqrt :
      (Real.sqrt (max 0 (hH.eigenvalues₀ m₀)) : ℂ) *
        (Real.sqrt (max 0 (hH.eigenvalues₀ m₀)) : ℂ) = (hH.eigenvalues₀ m₀ : ℂ) := by
    rw [max_eq_right hnonneg, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
  calc
    (Real.sqrt (max 0 (hH.eigenvalues₀ m₀)) : ℂ) * hH.eigenvectorBasis (topEigenIndex N) k *
        ((Real.sqrt (max 0 (hH.eigenvalues₀ m₀)) : ℂ) *
          (starRingEnd ℂ) (hH.eigenvectorBasis (topEigenIndex N) ℓ))
      = ((Real.sqrt (max 0 (hH.eigenvalues₀ m₀)) : ℂ) *
          (Real.sqrt (max 0 (hH.eigenvalues₀ m₀)) : ℂ)) *
        (hH.eigenvectorBasis (topEigenIndex N) k *
          (starRingEnd ℂ) (hH.eigenvectorBasis (topEigenIndex N) ℓ)) := by ring
    _ = (hH.eigenvalues₀ m₀ : ℂ) *
        (hH.eigenvectorBasis (topEigenIndex N) k *
          (starRingEnd ℂ) (hH.eigenvectorBasis (topEigenIndex N) ℓ)) := by rw [hsqrt]

/-- Passive RIS feasibility of `spectralRankOneVec`: when $\overline{\boldsymbol{\Theta}}$ is
positive semidefinite of rank at most $1$ with diagonal entries bounded by $1$,
`spectralRankOneVec` satisfies $|\theta_k|^2 \le 1$ for every RIS element $k$. -/
theorem isPassiveRISVec_spectralRankOneVec_of_rank_le_one {N : ℕ} [NeZero N]
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) (hrank : ΘBar.rank ≤ 1)
    (hdiag : ∀ k : Fin N, (ΘBar k k).re ≤ 1) :
    IsPassiveRISVec (spectralRankOneVec hPSD.isHermitian) := by
  rw [isPassiveRISVec_iff]
  intro k
  have hrec := congr_fun
    (congr_fun (vecMulVec_spectralRankOneVec_eq_of_rank_le_one hPSD hrank) k) k
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj'] at hrec
  rw [← Complex.ofReal_pow] at hrec
  have hre := congrArg Complex.re hrec
  rw [Complex.ofReal_re] at hre
  linarith [hdiag k]

/-- Entrywise unit-modulus phase projection mapping $z_k \in \mathbb{C}$ to $z_k / |z_k|$ when
$z_k \neq 0$ and to $1$ when $z_k = 0$. -/
def unitModulusPhaseProj {N : ℕ} (z : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ if z k = 0 then 1 else z k / (‖z k‖ : ℂ)

/-- Unfolding identity for `unitModulusPhaseProj`. -/
theorem unitModulusPhaseProj_def {N : ℕ} (z : Fin N → ℂ) (k : Fin N) :
    unitModulusPhaseProj z k = if z k = 0 then 1 else z k / (‖z k‖ : ℂ) := by
  rfl

@[simp]
theorem norm_unitModulusPhaseProj {N : ℕ} (z : Fin N → ℂ) (k : Fin N) :
    ‖unitModulusPhaseProj z k‖ = 1 := by
  rw [unitModulusPhaseProj_def]
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)

/-- For any nonzero entry $z_k \neq 0$, `unitModulusPhaseProj z k` equals $e^{j \angle z_k}$. -/
theorem unitModulusPhaseProj_eq_exp_arg {N : ℕ} {z : Fin N → ℂ} {k : Fin N} (hz : z k ≠ 0) :
    unitModulusPhaseProj z k = Complex.exp (Complex.I * (Complex.arg (z k) : ℂ)) := by
  rw [unitModulusPhaseProj_def]
  split_ifs with h0
  · exact (hz h0).elim
  · have hnorm : (‖z k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_eq_iff hnorm, mul_comm (Complex.exp _), mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I (z k)).symm

/-- Every vector produced by `unitModulusPhaseProj` satisfies the passive RIS constraint
`IsPassiveRISVec`. -/
theorem isPassiveRISVec_unitModulusPhaseProj {N : ℕ} (z : Fin N → ℂ) :
    IsPassiveRISVec (unitModulusPhaseProj z) := by
  rw [isPassiveRISVec_iff]
  intro k
  simp

/-- Passive-disc-projected principal-eigenvector RIS parameter vector, retaining
`spectralRankOneVec` wherever its modulus is at most $1$ and radially projecting onto the unit
circle otherwise. -/
def principalEigenRISVec {N : ℕ} [NeZero N] {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) : Fin N → ℂ :=
  fun k ↦
    if ‖spectralRankOneVec hH k‖ ≤ 1 then spectralRankOneVec hH k
    else unitModulusPhaseProj (spectralRankOneVec hH) k

/-- Unfolding identity for `principalEigenRISVec`. -/
theorem principalEigenRISVec_def {N : ℕ} [NeZero N] {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hH : ΘBar.IsHermitian) (k : Fin N) :
    principalEigenRISVec hH k =
      if ‖spectralRankOneVec hH k‖ ≤ 1 then spectralRankOneVec hH k
      else unitModulusPhaseProj (spectralRankOneVec hH) k := by
  rfl

/-- `principalEigenRISVec hH` satisfies the passive RIS amplitude constraint `IsPassiveRISVec` for
every Hermitian matrix `ΘBar`, regardless of rank. -/
theorem isPassiveRISVec_principalEigenRISVec {N : ℕ} [NeZero N]
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hH : ΘBar.IsHermitian) :
    IsPassiveRISVec (principalEigenRISVec hH) := by
  rw [isPassiveRISVec_iff]
  intro k
  rw [principalEigenRISVec_def]
  split_ifs with hle
  · nlinarith [norm_nonneg (spectralRankOneVec hH k)]
  · simp

/-- Whenever `spectralRankOneVec hH` already lies in the passive RIS disc, `principalEigenRISVec`
agrees with `spectralRankOneVec` identically. -/
theorem principalEigenRISVec_eq_spectralRankOneVec {N : ℕ} [NeZero N]
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} {hH : ΘBar.IsHermitian}
    (hpass : IsPassiveRISVec (spectralRankOneVec hH)) :
    principalEigenRISVec hH = spectralRankOneVec hH := by
  ext k
  rw [principalEigenRISVec_def, ite_eq_left_iff]
  intro hnot
  exact (hnot (hpass.norm_le_one k)).elim

/-- Exact rank-one recovery for `principalEigenRISVec` when $\overline{\boldsymbol{\Theta}}$ is
positive semidefinite of rank at most $1$ with diagonal bounded by $1$. -/
theorem vecMulVec_principalEigenRISVec_eq_of_rank_le_one {N : ℕ} [NeZero N]
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) (hrank : ΘBar.rank ≤ 1)
    (hdiag : ∀ k : Fin N, (ΘBar k k).re ≤ 1) :
    Matrix.vecMulVec (principalEigenRISVec hPSD.isHermitian)
      (star (principalEigenRISVec hPSD.isHermitian)) = ΘBar := by
  rw [principalEigenRISVec_eq_spectralRankOneVec
    (isPassiveRISVec_spectralRankOneVec_of_rank_le_one hPSD hrank hdiag)]
  exact vecMulVec_spectralRankOneVec_eq_of_rank_le_one hPSD hrank

/-- Hermitian positive semidefinite matrix square root
$\boldsymbol{L} = \boldsymbol{U} \mathrm{diag}(\sqrt{\boldsymbol{\lambda}})
\boldsymbol{U}^{\mathrm{H}}$ of a positive semidefinite matrix $\overline{\boldsymbol{\Theta}}$
used to generate correlated Gaussian randomization samples. -/
def posSemidefSqrt {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) : Matrix (Fin N) (Fin N) ℂ :=
  (hPSD.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.diagonal (fun j ↦ (Real.sqrt (hPSD.isHermitian.eigenvalues j) : ℂ)) *
    star (hPSD.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)

/-- Unfolding identity for `posSemidefSqrt`. -/
theorem posSemidefSqrt_def {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    posSemidefSqrt hPSD =
      (hPSD.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun j ↦ (Real.sqrt (hPSD.isHermitian.eigenvalues j) : ℂ)) *
        star (hPSD.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

/-- `posSemidefSqrt hPSD` is positive semidefinite. -/
theorem posSemidef_posSemidefSqrt {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    (posSemidefSqrt hPSD).PosSemidef := by
  rw [posSemidefSqrt_def, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff]
  intro j
  exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)

/-- `posSemidefSqrt hPSD` is Hermitian ($\boldsymbol{L}^{\mathrm{H}} = \boldsymbol{L}$). -/
theorem isHermitian_posSemidefSqrt {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    (posSemidefSqrt hPSD).IsHermitian :=
  (posSemidef_posSemidefSqrt hPSD).isHermitian

/-- Exact covariance factorization $\boldsymbol{L} \boldsymbol{L}^{\mathrm{H}} =
\overline{\boldsymbol{\Theta}}$ for `L = posSemidefSqrt hPSD`. -/
theorem posSemidefSqrt_mul_conjTranspose {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    posSemidefSqrt hPSD * (posSemidefSqrt hPSD)ᴴ = ΘBar := by
  rw [(isHermitian_posSemidefSqrt hPSD).eq, posSemidefSqrt_def]
  set U := hPSD.isHermitian.eigenvectorUnitary
  set dSqrt : Fin N → ℂ := fun j ↦ (Real.sqrt (hPSD.isHermitian.eigenvalues j) : ℂ)
  have hunit : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hmul :
      ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal dSqrt *
          star (U : Matrix (Fin N) (Fin N) ℂ)) *
        ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal dSqrt *
          star (U : Matrix (Fin N) (Fin N) ℂ)) =
      (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun j ↦ dSqrt j * dSqrt j) *
        star (U : Matrix (Fin N) (Fin N) ℂ) := by
    calc
      ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal dSqrt *
          star (U : Matrix (Fin N) (Fin N) ℂ)) *
        ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal dSqrt *
          star (U : Matrix (Fin N) (Fin N) ℂ))
        = (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal dSqrt *
            (star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)) *
            Matrix.diagonal dSqrt * star (U : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal dSqrt * Matrix.diagonal dSqrt) *
            star (U : Matrix (Fin N) (Fin N) ℂ) := by
          rw [hunit, Matrix.mul_one, Matrix.mul_assoc ((U : Matrix (Fin N) (Fin N) ℂ))]
      _ = (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun j ↦ dSqrt j * dSqrt j) *
            star (U : Matrix (Fin N) (Fin N) ℂ) := by
          rw [Matrix.diagonal_mul_diagonal]
  rw [hmul]
  have hd : (fun j ↦ dSqrt j * dSqrt j) = RCLike.ofReal ∘ hPSD.isHermitian.eigenvalues := by
    ext j
    dsimp [dSqrt]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPSD.eigenvalues_nonneg j)]
  rw [hd]
  exact hPSD.isHermitian.spectral_theorem.symm

/-- Every positive semidefinite complex matrix $\overline{\boldsymbol{\Theta}}$ admits a positive
semidefinite factor $\boldsymbol{L}$ satisfying $\boldsymbol{L}\boldsymbol{L}^{\mathrm{H}} =
\overline{\boldsymbol{\Theta}}$. -/
theorem exists_mul_conjTranspose_eq_of_posSemidef {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    ∃ L : Matrix (Fin N) (Fin N) ℂ, L.PosSemidef ∧ L * Lᴴ = ΘBar :=
  ⟨posSemidefSqrt hPSD, posSemidef_posSemidefSqrt hPSD, posSemidefSqrt_mul_conjTranspose hPSD⟩

/-- Isotropic covariance propagation identity $\boldsymbol{L} \boldsymbol{I}_N
\boldsymbol{L}^{\mathrm{H}} = \boldsymbol{L}\boldsymbol{L}^{\mathrm{H}}$ for linear Gaussian
randomization transforms $\boldsymbol{z} = \boldsymbol{L} \boldsymbol{\xi}$ of unit-covariance
draws $\mathbb{E}[\boldsymbol{\xi}\boldsymbol{\xi}^{\mathrm{H}}] = \boldsymbol{I}_N$. -/
theorem mul_one_mul_conjTranspose {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) :
    L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = L * Lᴴ := by
  rw [Matrix.mul_one]

/-- Transforming an isotropic unit-covariance matrix $\boldsymbol{I}_N$ by `posSemidefSqrt hPSD`
yields exact target covariance $\overline{\boldsymbol{\Theta}}$. -/
theorem posSemidefSqrt_mul_one_mul_conjTranspose {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    posSemidefSqrt hPSD * (1 : Matrix (Fin N) (Fin N) ℂ) * (posSemidefSqrt hPSD)ᴴ = ΘBar := by
  rw [mul_one_mul_conjTranspose, posSemidefSqrt_mul_conjTranspose]

/-- Sample-wise outer-product covariance identity
$(\boldsymbol{L}\boldsymbol{\xi})(\boldsymbol{L}\boldsymbol{\xi})^{\mathrm{H}} =
\boldsymbol{L}(\boldsymbol{\xi}\boldsymbol{\xi}^{\mathrm{H}})\boldsymbol{L}^{\mathrm{H}}$ for any
randomization draw $\boldsymbol{\xi} \in \mathbb{C}^N$. -/
theorem vecMulVec_mulVec_conjTranspose {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ)
    (ξ : Fin N → ℂ) :
    Matrix.vecMulVec (L *ᵥ ξ) (star (L *ᵥ ξ)) = L * Matrix.vecMulVec ξ (star ξ) * Lᴴ := by
  ext k ℓ
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
    star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Passive RIS candidate vector extracted from a Gaussian randomization draw $\boldsymbol{\xi}$
via $\boldsymbol{z} = \boldsymbol{L}\boldsymbol{\xi}$ followed by `unitModulusPhaseProj`. -/
def gaussianRandRISVec {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) (ξ : Fin N → ℂ) : Fin N → ℂ :=
  unitModulusPhaseProj (posSemidefSqrt hPSD *ᵥ ξ)

/-- Every Gaussian randomization candidate `gaussianRandRISVec hPSD ξ` satisfies
`IsPassiveRISVec`. -/
theorem isPassiveRISVec_gaussianRandRISVec {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) (ξ : Fin N → ℂ) :
    IsPassiveRISVec (gaussianRandRISVec hPSD ξ) :=
  isPassiveRISVec_unitModulusPhaseProj _

/-- Equivalence between Fair-RiFe weight ordering and inverse RIS-to-target channel power gain
ordering: target locations experiencing worse path-loss gain `beta2` receive larger weights. -/
theorem fairWeight_le_fairWeight_iff_beta2 {Nw : ℕ} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {q : EuclideanSpace ℝ (Fin 3)} {wSample : Fin Nw → EuclideanSpace ℝ (Fin 3)}
    {i j : Fin Nw} (hi : q ≠ wSample i) (hj : q ≠ wSample j) :
    fairWeight q wSample i ≤ fairWeight q wSample j ↔
      beta2 β₀ q (wSample j) ≤ beta2 β₀ q (wSample i) := by
  have hsi : 0 < ‖q - wSample i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))
  have hsj : 0 < ‖q - wSample j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hj))
  rw [fairWeight_le_fairWeight_iff, beta2_eq, beta2_eq,
    div_le_div_iff_of_pos_left hβ₀ hsj hsi, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

end RankOneExtraction

end

end Papers.arxiv_2105_03636
