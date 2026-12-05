module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2111_03905.Defs
public import Papers.arxiv_2111_03905.FisherTensor
public import TauCeti.Analysis.Normed.Operator.Coercive
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.LinearAlgebra.Matrix.BlockCholesky
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Patch Covariance Schur Positivity, Fisher Metric Coercivity, and GMRF Entropy

This module formalizes Sections 3.1–3.5 and Figure 3 (`elsarticle-template.tex:361-406`,
`matriz_covariancia.pdf`) of Alexandre L. M. Levada's *Geodesic curves in Gaussian random field
manifolds* (`arXiv:2111.03905v1`) using standard Lean axioms:

1. **Fig. 3 `9 × 9` patch covariance decomposition (`patchCenterEquiv`, `extractPatchCov9`)**:
   - Equivalence `Unit ⊕ Fin 8 ≃ Fin 9` isolating the central index `4 : Fin 9` (pixel 5 of 1..9)
     and the 8 neighboring indices, block reconstruction `patchCovMatrix_extractPatchCov9`, and
     positive-definiteness equivalence `extractPatchCov9_posDef_iff`.
2. **Schur-complement positive-definiteness (`patchCovMatrix_posDef_iff`)**:
   - Block Schur criterion `(patchCovMatrix σ2 ρ sigmaM).PosDef ↔ sigmaM.PosDef ∧ ρ ⬝ᵥ (sigmaM⁻¹
     *ᵥ ρ) < σ2`, equivalence with `gmrfSchurDomain`, and strict positivity of `σ2`, `‖Σ_p⁻‖₊`,
     `σ2 - 2 β ‖ρ‖₊ + β² ‖Σ_p⁻‖₊`, and the `2 × 2` determinant `(a * c - b^2)`.
3. **Fisher metric SPD & coercivity (`gmrfFisherMatrix_posDef`, `isCoercive_gmrfFisherBilin`)**:
   - Exact sum-of-squares decomposition of `v ⬝ᵥ (gmrfFisherMatrix ... *ᵥ v)`, strict positive
     definiteness of `gmrfFisherMatrix` (and its entries and `2 × 2` block determinant) on the
     Schur domain, and coercivity `IsCoercive (gmrfFisherBilin ...)` via sphere compactness.
4. **GMRF differential entropy (Section 3.5, Eqs. `\ref{eq:entropia1}`–`\ref{eq:entropia2}`)**:
   - Exact negative expected log local conditional density `integral_neg_log_gmrfLocalDensity`,
     summation expansion `gmrfEntropy_eq_sum`, `β = 0` Gaussian reduction `gmrfEntropy_beta_zero`,
     and identification with `InformationTheory.diffEntropy (gaussianReal μ σ2.toNNReal)`.
5. **Non-vacuity non-diagonal `Fin 8` witness (`witnessSigmaM`, `witnessRho`, `witnessTheta`)**:
   - Explicit symmetric non-diagonal `8 × 8` neighbor covariance matrix `I + (1 / 8) 11ᵀ` with
     verified Schur domain membership, patch covariance `PosDef`, Fisher `PosDef`, and coercivity.

## Main declarations

- `Papers.arxiv_2111_03905.patchCenterEquiv`, `extractPatchCov9`,
  `patchCovMatrix_extractPatchCov9`, `extractPatchCov9_posDef_iff`: `9 × 9` block extraction and
  positive-definiteness equivalence.
- `Papers.arxiv_2111_03905.patchCovMatrix_posDef_iff`,
  `gmrfSchurDomain_iff_patchCovMatrix_posDef`, `gmrfFisherMatrix_posDef`,
  `isCoercive_gmrfFisherBilin`: Schur-complement positive-definiteness and Fisher metric
  coercivity.
- `Papers.arxiv_2111_03905.integral_neg_log_gmrfLocalDensity`, `gmrfEntropy_eq_sum`,
  `gaussianEntropy_eq_diffEntropy`: Section 3.5 GMRF differential entropy identities.
- `Papers.arxiv_2111_03905.witnessSigmaM`, `witnessRho`, `witnessTheta`,
  `witnessTheta_mem_schurDomain`, `witnessFisherBilin_isCoercive`: concrete non-diagonal `Fin 8`
  non-vacuity witness.

## Source correspondence

- Sections 3.1–3.5 (`elsarticle-template.tex:187-406`, Fig. `\ref{fig:cov_matrix}`,
  `matriz_covariancia.pdf`, ``, ``).

## Formalization Notes

- None. (Positive-definiteness of `Σ_p` and `g(θ)` on `gmrfSchurDomain` makes explicit the domain
  positivity implicit in Section 3.)
-/

public section

open Matrix Real MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2111_03905

/-! ### 1. Fig. 3 `9 × 9` patch covariance decomposition -/

section Fig3PatchDecomposition

/-- Equivalence between `Unit ⊕ Fin 8` and `Fin 9`: `Sum.inl ()` maps to the central index `4`
(entry 5 of 1..9), and `Sum.inr k` enumerates the 8 neighboring indices `{0, 1, 2, 3, 5, 6, 7, 8}`
in order. -/
def patchCenterEquiv : Unit ⊕ Fin 8 ≃ Fin 9 where
  toFun
    | Sum.inl () => 4
    | Sum.inr k => if k.val < 4 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  invFun i :=
    if i.val = 4 then Sum.inl ()
    else if h : i.val < 4 then Sum.inr ⟨i.val, by omega⟩
    else Sum.inr ⟨i.val - 1, by omega⟩
  left_inv x := by
    rcases x with ⟨⟩ | k
    · simp
    · fin_cases k <;> decide
  right_inv i := by
    fin_cases i <;> decide

/-- Definitional unfolding of `patchCenterEquiv` as a function `Unit ⊕ Fin 8 → Fin 9`. -/
lemma patchCenterEquiv_def :
    (patchCenterEquiv : Unit ⊕ Fin 8 → Fin 9) =
      Sum.elim (fun _ ↦ 4)
        (fun k ↦ if k.val < 4 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩) := by
  ext x
  rcases x with ⟨⟩ | k <;> rfl

/-- Pointwise forward evaluation of `patchCenterEquiv`. -/
@[simp, grind =] lemma patchCenterEquiv_apply (x : Unit ⊕ Fin 8) :
    patchCenterEquiv x =
      Sum.elim (fun _ ↦ (4 : Fin 9))
        (fun k : Fin 8 ↦ if k.val < 4 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩) x := by
  rcases x with ⟨⟩ | k <;> rfl

/-- Pointwise inverse evaluation of `patchCenterEquiv`. -/
@[simp, grind =] lemma patchCenterEquiv_symm_apply (i : Fin 9) :
    patchCenterEquiv.symm i =
      if i.val = 4 then Sum.inl ()
      else if h : i.val < 4 then Sum.inr ⟨i.val, by omega⟩
      else Sum.inr ⟨i.val - 1, by omega⟩ := by rfl

/-- `patchCenterEquiv` sends the central coordinate `Sum.inl ()` to `4 : Fin 9`. -/
lemma patchCenterEquiv_inl : patchCenterEquiv (Sum.inl ()) = 4 := by simp

/-- `patchCenterEquiv` sends a neighbor coordinate `Sum.inr k` to `k` (`k < 4`) or `k + 1`. -/
lemma patchCenterEquiv_inr (k : Fin 8) :
    patchCenterEquiv (Sum.inr k) =
      if k.val < 4 then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩ := by simp

/-- `patchCenterEquiv.symm` sends the central index `4 : Fin 9` back to `Sum.inl ()`. -/
lemma patchCenterEquiv_symm_four : patchCenterEquiv.symm 4 = Sum.inl () := by simp

/-- Extract the `(Unit ⊕ Fin 8) × (Unit ⊕ Fin 8)` block patch covariance matrix from a
`9 × 9` covariance matrix `S9` by reordering rows and columns along `patchCenterEquiv`. -/
def extractPatchCov9 (S9 : Matrix (Fin 9) (Fin 9) ℝ) :
    Matrix (Unit ⊕ Fin 8) (Unit ⊕ Fin 8) ℝ :=
  S9.submatrix patchCenterEquiv patchCenterEquiv

/-- Definitional unfolding of `extractPatchCov9`. -/
lemma extractPatchCov9_def (S9 : Matrix (Fin 9) (Fin 9) ℝ) :
    extractPatchCov9 S9 = S9.submatrix patchCenterEquiv patchCenterEquiv := by rfl

/-- Entrywise evaluation of `extractPatchCov9`. -/
@[simp, grind =] lemma extractPatchCov9_apply (S9 : Matrix (Fin 9) (Fin 9) ℝ)
    (a b : Unit ⊕ Fin 8) :
    extractPatchCov9 S9 a b = S9 (patchCenterEquiv a) (patchCenterEquiv b) := by rfl

/-- Reconstructing `extractPatchCov9 S9` from its central variance, cross-covariance vector
`patchCrossCov`, and `8 × 8` neighbor submatrix `patchNbrCov` recovers `extractPatchCov9 S9`
whenever `S9` is symmetric. -/
theorem patchCovMatrix_extractPatchCov9 {S9 : Matrix (Fin 9) (Fin 9) ℝ} (hs : S9.IsSymm) :
    patchCovMatrix (patchCenterVar (extractPatchCov9 S9))
        (patchCrossCov (extractPatchCov9 S9)) (patchNbrCov (extractPatchCov9 S9)) =
      extractPatchCov9 S9 := by
  refine patchCovMatrix_reconstruct ?_
  ext a b
  simpa [extractPatchCov9_apply] using hs.apply (patchCenterEquiv a) (patchCenterEquiv b)

/-- Reindexing `extractPatchCov9 S9` back by `patchCenterEquiv` recovers `S9`. -/
theorem extractPatchCov9_reindex (S9 : Matrix (Fin 9) (Fin 9) ℝ) :
    (extractPatchCov9 S9).reindex patchCenterEquiv patchCenterEquiv = S9 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, extractPatchCov9_apply,
    Equiv.apply_symm_apply]

/-- Positive-definiteness of a `9 × 9` matrix `S9` is equivalent to positive-definiteness of
its center/neighbor block extraction `extractPatchCov9 S9`. -/
theorem extractPatchCov9_posDef_iff {S9 : Matrix (Fin 9) (Fin 9) ℝ} :
    (extractPatchCov9 S9).PosDef ↔ S9.PosDef := by
  constructor
  · intro h
    have hsub := h.submatrix patchCenterEquiv.symm.injective
    have heq :
        (extractPatchCov9 S9).submatrix patchCenterEquiv.symm patchCenterEquiv.symm = S9 := by
      ext i j
      simp only [Matrix.submatrix_apply, extractPatchCov9_apply, Equiv.apply_symm_apply]
    rwa [heq] at hsub
  · intro h
    rw [extractPatchCov9_def]
    exact h.submatrix patchCenterEquiv.injective

end Fig3PatchDecomposition

/-! ### 2. Schur-complement positive-definiteness and entry-sum positivity -/

section SchurPosDef

private lemma unit_matrix_posDef_iff (M : Matrix Unit Unit ℝ) : M.PosDef ↔ 0 < M () () := by
  constructor
  · intro h
    exact h.diag_pos
  · intro hpos
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext ⟨⟩ ⟨⟩
      simp
    · have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
      have hsq : 0 < x () ^ 2 := sq_pos_of_ne_zero hx0
      have hcalc : star x ⬝ᵥ (M *ᵥ x) = M () () * x () ^ 2 := by
        simp only [dotProduct, mulVec, Fintype.sum_unique, star_trivial]
        ring
      rw [hcalc]
      exact mul_pos hpos hsq

/-- **Schur-complement criterion for `patchCovMatrix`**: the `(1 + |η|) × (1 + |η|)` patch
covariance matrix is positive definite if and only if the neighbor covariance submatrix `sigmaM`
is positive definite and the conditional variance `σ² - ρᵀ (sigmaM)⁻¹ ρ` is strictly positive. -/
theorem patchCovMatrix_posDef_iff {η : Type*} [Fintype η] [DecidableEq η]
    {σ2 : ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} :
    (patchCovMatrix σ2 ρ sigmaM).PosDef ↔ sigmaM.PosDef ∧ ρ ⬝ᵥ (sigmaM⁻¹ *ᵥ ρ) < σ2 := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ σ2
  let B : Matrix Unit η ℝ := Matrix.of fun _ j ↦ ρ j
  have hBconj : Bᴴ = Matrix.of fun j _ ↦ ρ j := by
    ext j u
    rw [Matrix.conjTranspose_apply]
    simp [B]
  have hblk : patchCovMatrix σ2 ρ sigmaM = Matrix.fromBlocks A B Bᴴ sigmaM := by
    rw [patchCovMatrix_def, hBconj]
    rfl
  rw [hblk, Matrix.posDef_fromBlocks_iff₂₂]
  refine and_congr_right fun _ ↦ ?_
  rw [unit_matrix_posDef_iff]
  have hcalc : (A - B * sigmaM⁻¹ * Bᴴ) () () = σ2 - ρ ⬝ᵥ (sigmaM⁻¹ *ᵥ ρ) := by
    rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, hBconj]
    simp [A, B, dotProduct, Matrix.mulVec]
  rw [hcalc, sub_pos]

/-- On a positive-definite neighbor covariance matrix `sigmaM`, membership in `gmrfSchurDomain`
is equivalent to positive definiteness of `patchCovMatrix (θ 1) ρ sigmaM` together with the
nondegeneracy condition `1 - θ 2 * |η| ≠ 0`. -/
theorem gmrfSchurDomain_iff_patchCovMatrix_posDef {η : Type*} [Fintype η] [DecidableEq η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ gmrfSchurDomain ρ sigmaM ↔
      (patchCovMatrix (θ 1) ρ sigmaM).PosDef ∧ 1 - θ 2 * (Fintype.card η : ℝ) ≠ 0 := by
  rw [mem_gmrfSchurDomain_iff, patchCovMatrix_posDef_iff]
  exact and_congr_left fun _ ↦ (and_iff_right hM).symm

private lemma patchCovMatrix_quadForm_basis_eq {η : Type*} [Fintype η]
    (σ2 β : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (s t : ℝ) :
    let u : Unit ⊕ η → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -β)
    let w : Unit ⊕ η → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    let x := s • u + t • w
    x ⬝ᵥ (patchCovMatrix σ2 ρ sigmaM *ᵥ x) =
      (σ2 - 2 * β * vecEntrySum ρ + β ^ 2 * matEntrySum sigmaM) * s ^ 2 +
        2 * (vecEntrySum ρ - β * matEntrySum sigmaM) * s * t +
        matEntrySum sigmaM * t ^ 2 := by
  intro u w x
  have hxinl : x (Sum.inl ()) = s := by simp [x, u, w]
  have hxinr (j : η) : x (Sum.inr j) = t - β * s := by
    simp only [x, u, w, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
    ring
  have hsum : x ⬝ᵥ (patchCovMatrix σ2 ρ sigmaM *ᵥ x) =
      x (Sum.inl ()) * (patchCovMatrix σ2 ρ sigmaM (Sum.inl ()) (Sum.inl ()) * x (Sum.inl ()) +
        ∑ k : η, patchCovMatrix σ2 ρ sigmaM (Sum.inl ()) (Sum.inr k) * x (Sum.inr k)) +
      ∑ j : η, x (Sum.inr j) *
        (patchCovMatrix σ2 ρ sigmaM (Sum.inr j) (Sum.inl ()) * x (Sum.inl ()) +
          ∑ k : η, patchCovMatrix σ2 ρ sigmaM (Sum.inr j) (Sum.inr k) * x (Sum.inr k)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique]
  rw [hsum, hxinl]
  simp only [hxinr, patchCovMatrix_inl_inl, patchCovMatrix_inl_inr, patchCovMatrix_inr_inl,
    patchCovMatrix_inr_inr]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← vecEntrySum_def, ← matEntrySum_def]
  ring

private lemma patchCovMatrix_quadForm_basis_pos {η : Type*} [Fintype η] [Nonempty η]
    {σ2 : ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ}
    (hS : (patchCovMatrix σ2 ρ sigmaM).PosDef) (β s t : ℝ) (hst : s ≠ 0 ∨ t ≠ 0) :
    0 < (σ2 - 2 * β * vecEntrySum ρ + β ^ 2 * matEntrySum sigmaM) * s ^ 2 +
      2 * (vecEntrySum ρ - β * matEntrySum sigmaM) * s * t +
      matEntrySum sigmaM * t ^ 2 := by
  classical
  let u : Unit ⊕ η → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -β)
  let w : Unit ⊕ η → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let x := s • u + t • w
  have hxne : x ≠ 0 := by
    intro hx0
    have hinl : x (Sum.inl ()) = s := by simp [x, u, w]
    have hs0 : s = 0 := by simpa [hinl] using congrFun hx0 (Sum.inl ())
    obtain ⟨j₀⟩ := ‹Nonempty η›
    have hinr : x (Sum.inr j₀) = t - β * s := by
      simp only [x, u, w, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
      ring
    have ht0 : t = 0 := by
      have h0 := congrFun hx0 (Sum.inr j₀)
      rw [hinr, hs0, mul_zero, sub_zero] at h0
      exact h0
    exact hst.elim (fun h ↦ h hs0) (fun h ↦ h ht0)
  rw [← patchCovMatrix_quadForm_basis_eq σ2 β ρ sigmaM s t]
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hxne

/-- If `patchCovMatrix σ2 ρ sigmaM` is positive definite, then the central variance `σ2` is
strictly positive. -/
theorem patchCovMatrix_var_pos {η : Type*} {σ2 : ℝ} {ρ : η → ℝ}
    {sigmaM : Matrix η η ℝ} (hS : (patchCovMatrix σ2 ρ sigmaM).PosDef) : 0 < σ2 := by
  simpa using hS.diag_pos (i := Sum.inl ())

/-- If `patchCovMatrix σ2 ρ sigmaM` is positive definite and `η` is nonempty, then the neighbor
covariance entry sum `matEntrySum sigmaM` is strictly positive. -/
theorem matEntrySum_pos_of_patchCovMatrix_posDef {η : Type*} [Fintype η] [Nonempty η]
    {σ2 : ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ}
    (hS : (patchCovMatrix σ2 ρ sigmaM).PosDef) : 0 < matEntrySum sigmaM := by
  have h := patchCovMatrix_quadForm_basis_pos hS 0 0 1 (Or.inr one_ne_zero)
  simpa using h

/-- If `patchCovMatrix σ2 ρ sigmaM` is positive definite and `η` is nonempty, then the residual
variance `σ2 - 2 β ‖ρ‖₊ + β² ‖Σ_p⁻‖₊` is strictly positive for all `β : ℝ`. -/
theorem patchCovMatrix_residualVar_pos {η : Type*} [Fintype η] [Nonempty η]
    {σ2 : ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ}
    (hS : (patchCovMatrix σ2 ρ sigmaM).PosDef) (β : ℝ) :
    0 < σ2 - 2 * β * vecEntrySum ρ + β ^ 2 * matEntrySum sigmaM := by
  have h := patchCovMatrix_quadForm_basis_pos hS β 1 0 (Or.inl one_ne_zero)
  simpa using h

/-- If `patchCovMatrix σ2 ρ sigmaM` is positive definite and `η` is nonempty, then the reduced
`2 × 2` determinant `(σ2 - 2 β ‖ρ‖₊ + β² ‖Σ_p⁻‖₊) * ‖Σ_p⁻‖₊ - (‖ρ‖₊ - β ‖Σ_p⁻‖₊)^2` is
strictly positive for every `β : ℝ`. -/
theorem patchCovMatrix_schurDet_pos {η : Type*} [Fintype η] [Nonempty η]
    {σ2 : ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ}
    (hS : (patchCovMatrix σ2 ρ sigmaM).PosDef) (β : ℝ) :
    0 < (σ2 - 2 * β * vecEntrySum ρ + β ^ 2 * matEntrySum sigmaM) * matEntrySum sigmaM -
      (vecEntrySum ρ - β * matEntrySum sigmaM) ^ 2 := by
  set a := σ2 - 2 * β * vecEntrySum ρ + β ^ 2 * matEntrySum sigmaM
  set b := vecEntrySum ρ - β * matEntrySum sigmaM
  set c := matEntrySum sigmaM
  have hc : 0 < c := matEntrySum_pos_of_patchCovMatrix_posDef hS
  have h := patchCovMatrix_quadForm_basis_pos hS β c (-b) (Or.inl hc.ne')
  have hfac : a * c ^ 2 + 2 * b * c * (-b) + c * (-b) ^ 2 = c * (a * c - b ^ 2) := by ring
  rw [hfac] at h
  exact (mul_pos_iff_of_pos_left hc).mp h

end SchurPosDef

/-! ### 3. Fisher metric positive-definiteness and coercivity -/

section FisherMetricCoercive

/-- Exact sum-of-squares representation of the quadratic form `v ⬝ᵥ (gmrfFisherMatrix Δ R₁ R₂ θ
*ᵥ v)` whenever `θ 1 ≠ 0` and `a := θ 1 - 2 * θ 2 * R₁ + (θ 2)^2 * R₂ ≠ 0`. -/
theorem gmrfFisherMatrix_quadratic_eq (Δ : ℕ) (R₁ R₂ : ℝ) {θ : Fin 3 → ℝ}
    (hvar : θ 1 ≠ 0) (ha : θ 1 - 2 * θ 2 * R₁ + (θ 2) ^ 2 * R₂ ≠ 0) (v : Fin 3 → ℝ) :
    let a := θ 1 - 2 * θ 2 * R₁ + (θ 2) ^ 2 * R₂
    let b := R₁ - θ 2 * R₂
    let c := R₂
    let r := v 1 / (2 * (θ 1) ^ 2) + v 2 * b / (θ 1 * a)
    v ⬝ᵥ (gmrfFisherMatrix Δ R₁ R₂ θ *ᵥ v) =
      (v 0) ^ 2 * ((1 - θ 2 * (Δ : ℝ)) ^ 2 * a / (θ 1) ^ 2) +
        (r * a - v 1 / (2 * θ 1)) ^ 2 + 2 * a ^ 2 * r ^ 2 +
        (v 2) ^ 2 * (a * c - b ^ 2) / (θ 1) ^ 2 := by
  have hsum : v ⬝ᵥ (gmrfFisherMatrix Δ R₁ R₂ θ *ᵥ v) =
      v 0 ^ 2 * gmrfFisher11 Δ R₁ R₂ θ + v 1 ^ 2 * gmrfFisher22 R₁ R₂ θ +
        2 * v 1 * v 2 * gmrfFisher23 R₁ R₂ θ + v 2 ^ 2 * gmrfFisher33 R₁ R₂ θ := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, gmrfFisherMatrix_00,
      gmrfFisherMatrix_01, gmrfFisherMatrix_02, gmrfFisherMatrix_10, gmrfFisherMatrix_11,
      gmrfFisherMatrix_12, gmrfFisherMatrix_20, gmrfFisherMatrix_21, gmrfFisherMatrix_22]
    ring
  rw [hsum, gmrfFisher11_def, gmrfFisher22_def, gmrfFisher23_def, gmrfFisher33_def]
  dsimp only
  set A := θ 1 - 2 * θ 2 * R₁ + (θ 2) ^ 2 * R₂
  have hA : A ≠ 0 := ha
  field_simp [hvar, hA]
  dsimp only [A]
  ring

/-- The `3 × 3` GMRF Fisher metric matrix `gmrfFisherMatrix` is strictly positive definite
whenever `[Nonempty η]`, the patch covariance `patchCovMatrix (θ 1) ρ sigmaM` is positive
definite, and `1 - θ 2 * (Fintype.card η : ℝ) ≠ 0`. -/
theorem gmrfFisherMatrix_posDef {η : Type*} [Fintype η] [Nonempty η]
    {θ : Fin 3 → ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ}
    (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosDef)
    (hΔ : 1 - θ 2 * (Fintype.card η : ℝ) ≠ 0) :
    (gmrfFisherMatrix (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) θ).PosDef := by
  have hvar : 0 < θ 1 := patchCovMatrix_var_pos hS
  have ha : 0 < θ 1 - 2 * θ 2 * vecEntrySum ρ + (θ 2) ^ 2 * matEntrySum sigmaM :=
    patchCovMatrix_residualVar_pos hS (θ 2)
  have hdet : 0 <
      (θ 1 - 2 * θ 2 * vecEntrySum ρ + (θ 2) ^ 2 * matEntrySum sigmaM) * matEntrySum sigmaM -
        (vecEntrySum ρ - θ 2 * matEntrySum sigmaM) ^ 2 :=
    patchCovMatrix_schurDet_pos hS (θ 2)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (gmrfFisherMatrix_isSymm _ _ _ _)) fun v hv ↦ ?_
  rw [star_trivial, gmrfFisherMatrix_quadratic_eq (Fintype.card η) (vecEntrySum ρ)
    (matEntrySum sigmaM) hvar.ne' ha.ne' v]
  set a := θ 1 - 2 * θ 2 * vecEntrySum ρ + (θ 2) ^ 2 * matEntrySum sigmaM
  set b := vecEntrySum ρ - θ 2 * matEntrySum sigmaM
  set c := matEntrySum sigmaM
  set r := v 1 / (2 * (θ 1) ^ 2) + v 2 * b / (θ 1 * a)
  have hc0 : 0 < (1 - θ 2 * (Fintype.card η : ℝ)) ^ 2 * a / (θ 1) ^ 2 := by positivity
  have h0nn : 0 ≤ (v 0) ^ 2 * ((1 - θ 2 * (Fintype.card η : ℝ)) ^ 2 * a / (θ 1) ^ 2) := by
    positivity
  have h1nn : 0 ≤ (r * a - v 1 / (2 * θ 1)) ^ 2 := sq_nonneg _
  have h2nn : 0 ≤ 2 * a ^ 2 * r ^ 2 := by positivity
  have h3nn : 0 ≤ (v 2) ^ 2 * (a * c - b ^ 2) / (θ 1) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have ht0 : (v 0) ^ 2 * ((1 - θ 2 * (Fintype.card η : ℝ)) ^ 2 * a / (θ 1) ^ 2) = 0 := by
    linarith
  have ht1 : (r * a - v 1 / (2 * θ 1)) ^ 2 = 0 := by linarith
  have ht2 : 2 * a ^ 2 * r ^ 2 = 0 := by linarith
  have ht3 : (v 2) ^ 2 * (a * c - b ^ 2) / (θ 1) ^ 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.mp ht0 with hv0sq | hcz
    · exact sq_eq_zero_iff.mp hv0sq
    · exact absurd hcz hc0.ne'
  have hv2 : v 2 = 0 := by
    have hmul : (v 2) ^ 2 * (a * c - b ^ 2) = 0 :=
      (div_eq_zero_iff.mp ht3).resolve_right (pow_ne_zero 2 hvar.ne')
    rcases mul_eq_zero.mp hmul with hv2sq | hdetz
    · exact sq_eq_zero_iff.mp hv2sq
    · exact absurd hdetz hdet.ne'
  have hr0 : r = 0 := by
    have h2a : 2 * a ^ 2 ≠ 0 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left h2a)
  have hv1 : v 1 = 0 := by
    have hsub := sq_eq_zero_iff.mp ht1
    rw [hr0, zero_mul, zero_sub, neg_eq_zero, div_eq_zero_iff] at hsub
    exact hsub.resolve_right (mul_ne_zero two_ne_zero hvar.ne')
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- Every parameter point `θ ∈ gmrfSchurDomain ρ sigmaM` with positive-definite neighbor
covariance `sigmaM` and `[Nonempty η]` yields a strictly positive-definite Fisher matrix. -/
theorem gmrfFisherMatrix_posDef_of_mem_schurDomain {η : Type*} [Fintype η] [DecidableEq η]
    [Nonempty η] {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ gmrfSchurDomain ρ sigmaM) :
    (gmrfFisherMatrix (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) θ).PosDef := by
  obtain ⟨hS, hΔ⟩ := (gmrfSchurDomain_iff_patchCovMatrix_posDef hM θ).mp hθ
  exact gmrfFisherMatrix_posDef hS hΔ

/-- Strict positivity of `g₁₁(θ)` whenever `gmrfFisherMatrix Δ R₁ R₂ θ` is positive definite. -/
theorem gmrfFisher11_pos {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (hg : (gmrfFisherMatrix Δ R₁ R₂ θ).PosDef) : 0 < gmrfFisher11 Δ R₁ R₂ θ := by
  simpa using hg.diag_pos (i := 0)

/-- Strict positivity of `g₂₂(θ)` whenever `gmrfFisherMatrix Δ R₁ R₂ θ` is positive definite. -/
theorem gmrfFisher22_pos {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (hg : (gmrfFisherMatrix Δ R₁ R₂ θ).PosDef) : 0 < gmrfFisher22 R₁ R₂ θ := by
  simpa using hg.diag_pos (i := 1)

/-- Strict positivity of `g₃₃(θ)` whenever `gmrfFisherMatrix Δ R₁ R₂ θ` is positive definite. -/
theorem gmrfFisher33_pos {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (hg : (gmrfFisherMatrix Δ R₁ R₂ θ).PosDef) : 0 < gmrfFisher33 R₁ R₂ θ := by
  simpa using hg.diag_pos (i := 2)

/-- Strict positivity of the `(σ², β)` block determinant `g₂₂ g₃₃ - g₂₃²` whenever
`gmrfFisherMatrix Δ R₁ R₂ θ` is positive definite. -/
theorem gmrfFisherSubDet_pos {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (hg : (gmrfFisherMatrix Δ R₁ R₂ θ).PosDef) :
    0 < gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2 := by
  have hsub : ((gmrfFisherMatrix Δ R₁ R₂ θ).submatrix Fin.succ Fin.succ).PosDef :=
    hg.submatrix (Fin.succ_injective 2)
  have hdet := hsub.det_pos
  rw [Matrix.det_fin_two] at hdet
  simpa [sq] using hdet

/-- Bundled continuous bilinear metric form `g(θ)` on `EuclideanSpace ℝ (Fin 3)` associated to
`gmrfFisherMatrix Δ R₁ R₂ θ`. -/
noncomputable def gmrfFisherBilin (Δ : ℕ) (R₁ R₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  TauCeti.PDE.matrixBilinearForm (gmrfFisherMatrix Δ R₁ R₂ θ)

/-- Definitional unfolding of `gmrfFisherBilin`. -/
lemma gmrfFisherBilin_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    gmrfFisherBilin Δ R₁ R₂ θ =
      TauCeti.PDE.matrixBilinearForm (gmrfFisherMatrix Δ R₁ R₂ θ) := by rfl

/-- Evaluation of `gmrfFisherBilin` as the matrix dot product `u ⬝ᵥ (g(θ) *ᵥ v)`. -/
@[simp, grind =] lemma gmrfFisherBilin_apply (Δ : ℕ) (R₁ R₂ : ℝ)
    (θ u v : EuclideanSpace ℝ (Fin 3)) :
    gmrfFisherBilin Δ R₁ R₂ θ u v = u ⬝ᵥ (gmrfFisherMatrix Δ R₁ R₂ θ *ᵥ v) := by
  rw [gmrfFisherBilin_def, TauCeti.PDE.matrixBilinearForm_apply]

/-- Symmetry of the continuous bilinear Fisher metric form `gmrfFisherBilin`. -/
theorem gmrfFisherBilin_symm (Δ : ℕ) (R₁ R₂ : ℝ) (θ u v : EuclideanSpace ℝ (Fin 3)) :
    gmrfFisherBilin Δ R₁ R₂ θ u v = gmrfFisherBilin Δ R₁ R₂ θ v u := by
  rw [gmrfFisherBilin_apply, gmrfFisherBilin_apply, ← Matrix.dotProduct_transpose_mulVec,
    (gmrfFisherMatrix_isSymm Δ R₁ R₂ θ).eq]

/-- Coercivity of `gmrfFisherBilin` whenever `gmrfFisherMatrix Δ R₁ R₂ θ` is positive definite,
obtained via compactness of the unit sphere `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCoercive_gmrfFisherBilin {Δ : ℕ} {R₁ R₂ : ℝ} {θ : EuclideanSpace ℝ (Fin 3)}
    (hpos : (gmrfFisherMatrix Δ R₁ R₂ θ).PosDef) :
    IsCoercive (gmrfFisherBilin Δ R₁ R₂ θ) := by
  set B := gmrfFisherBilin Δ R₁ R₂ θ
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ B u u :=
    (B.continuous.clm_apply continuous_id)
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_isMinOn
    hne hcont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀
    norm_num at hu₀
  have hC : 0 < B u₀ u₀ := by
    rw [gmrfFisherBilin_apply]
    have hu₀' : (u₀ : Fin 3 → ℝ) ≠ 0 := fun h ↦ hu₀_ne (by ext i; exact congrFun h i)
    simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hu₀'
  refine ⟨B u₀ u₀, hC, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [norm_smul, hnu.ne']
  have hle : B u₀ u₀ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin hw
  have hscale : B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = (‖u‖ * ‖u‖)⁻¹ * B u u := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hscale, le_inv_mul_iff₀ (mul_pos hnu hnu)] at hle
  linarith

end FisherMetricCoercive

/-! ### 4. Section 3.5 GMRF differential entropy and univariate Gaussian reduction -/

section DifferentialEntropy

/-- **GMRF local conditional entropy**: `-E[log p(x_i | η_i, θ)] = H_β(θ)` under the
multivariate Gaussian law `N(μ 1, Σ_p)`. -/
theorem integral_neg_log_gmrfLocalDensity {η : Type*} [Fintype η] [DecidableEq η]
    (θ : Fin 3 → ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ)
    (hvar : 0 < θ 1) (hS : (patchCovMatrix (θ 1) ρ sigmaM).PosSemidef) :
    -∫ x : EuclideanSpace ℝ (Unit ⊕ η),
        Real.log (gmrfLocalDensity θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)))
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ η ↦ θ 0)
        (patchCovMatrix (θ 1) ρ sigmaM) =
      gmrfEntropy (vecEntrySum ρ) (matEntrySum sigmaM) θ := by
  set m : EuclideanSpace ℝ (Unit ⊕ η) := WithLp.toLp 2 fun _ ↦ θ 0
  set S := patchCovMatrix (θ 1) ρ sigmaM
  set P := multivariateGaussian m S
  set L : StrongDual ℝ (EuclideanSpace ℝ (Unit ⊕ η)) := gmrfResidualDual (θ 2)
  have heq : (fun x : EuclideanSpace ℝ (Unit ⊕ η) ↦
      Real.log (gmrfLocalDensity θ (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)))) =
      fun x ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * θ 1) -
        L (x - m) ^ 2 / (2 * θ 1) := by
    ext x
    rw [log_gmrfLocalDensity hvar, gmrfLogLocalDensity_def]
    congr 2
    rw [gmrfResidualDual_apply, gmrfLocalResidual_def]
    simp [m]
  have hint_sq : Integrable (fun x ↦ L (x - m) ^ 2) P := by
    have hprod := IsGaussian.integrable_prod_clm P (Finset.univ : Finset (Fin 2))
      (fun _ ↦ L) (fun _ ↦ -L m)
    refine hprod.congr (ae_of_all _ fun x ↦ ?_)
    have hL : L x + -L m = L (x - m) := by rw [map_sub, sub_eq_add_neg]
    simp [hL, sq]
  have hint_div : Integrable (fun x ↦ L (x - m) ^ 2 / (2 * θ 1)) P := hint_sq.div_const _
  rw [heq, integral_sub (integrable_const _) hint_div, integral_const, probReal_univ, one_smul,
    integral_div]
  have hsq : ∫ x, L (x - m) ^ 2 ∂P =
      θ 1 - 2 * θ 2 * vecEntrySum ρ + (θ 2) ^ 2 * matEntrySum sigmaM := by
    trans ∫ x, L (x - m) * L (x - m) ∂P
    · exact integral_congr_ae (ae_of_all _ fun x ↦ sq _)
    · rw [← integral_id_multivariateGaussian' (μ := m) (S := S),
        ← covarianceBilinDual_apply' IsGaussian.memLp_two_id]
      exact covarianceBilinDual_gmrfResidualDual θ ρ sigmaM hS
  rw [hsq, gmrfEntropy_def, gaussianEntropy_def]
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * θ 1) =
      Real.log (2 * Real.pi * θ 1) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * θ 1 = (2 * Real.pi * θ 1) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog]
  field_simp [hvar.ne']
  ring

/-- Explicit neighborhood-sum expansion of `gmrfEntropy`. -/
theorem gmrfEntropy_eq_sum {η : Type*} [Fintype η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    gmrfEntropy (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      gaussianEntropy (θ 1) - (θ 2 / θ 1) * ∑ j : η, ρ j +
        ((θ 2) ^ 2 / (2 * θ 1)) * ∑ j : η, ∑ k : η, sigmaM j k := by
  rw [gmrfEntropy_def, vecEntrySum_def, matEntrySum_def]
  ring

/-- When the inverse temperature vanishes (`θ 2 = 0`), `gmrfEntropy` reduces to
`gaussianEntropy`. -/
theorem gmrfEntropy_beta_zero (R₁ R₂ : ℝ) {θ : Fin 3 → ℝ} (hbeta : θ 2 = 0) :
    gmrfEntropy R₁ R₂ θ = gaussianEntropy (θ 1) := by
  simp [gmrfEntropy_def, hbeta]

/-- Identification of the paper's `gaussianEntropy σ2` with PaperLib's canonical
`InformationTheory.diffEntropy (gaussianReal μ σ2.toNNReal)` for `0 < σ2`. -/
theorem gaussianEntropy_eq_diffEntropy (μ : ℝ) {σ2 : ℝ} (hvar : 0 < σ2) :
    (gaussianEntropy σ2 : EReal) =
      InformationTheory.diffEntropy (gaussianReal μ σ2.toNNReal) := by
  have hv : σ2.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  rw [InformationTheory.diffEntropy_gaussianReal μ hv, gaussianEntropy_def,
    Real.coe_toNNReal σ2 hvar.le]
  norm_num

end DifferentialEntropy

/-! ### 5. Non-vacuity non-diagonal `Fin 8` witness -/

section NonDiagonalWitness

/-- Explicit symmetric, non-diagonal `8 × 8` neighbor covariance matrix `I + (1 / 8) 11ᵀ`. -/
noncomputable def witnessSigmaM : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal (fun _ ↦ 1) + (1 / 8 : ℝ) • Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `witnessSigmaM`. -/
lemma witnessSigmaM_def :
    witnessSigmaM = Matrix.diagonal (fun _ ↦ 1) + (1 / 8 : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
  rfl

/-- Entrywise evaluation of `witnessSigmaM`. -/
@[simp, grind =] lemma witnessSigmaM_apply (i j : Fin 8) :
    witnessSigmaM i j = (if i = j then (1 : ℝ) else 0) + (1 / 8 : ℝ) := by
  simp [witnessSigmaM_def, Matrix.one_apply]

/-- Explicit constant cross-covariance vector `ρ = (1 / 5, ..., 1 / 5)` on `Fin 8`. -/
noncomputable def witnessRho : Fin 8 → ℝ := fun _ ↦ (1 / 5 : ℝ)

/-- Definitional unfolding of `witnessRho`. -/
lemma witnessRho_def : witnessRho = fun _ : Fin 8 ↦ (1 / 5 : ℝ) := by rfl

/-- Pointwise evaluation of `witnessRho`. -/
@[simp, grind =] lemma witnessRho_apply (j : Fin 8) : witnessRho j = (1 / 5 : ℝ) := by rfl

/-- Explicit parameter vector `(μ, σ², β) = (0, 1, 1 / 16)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def witnessTheta : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, (1 / 16 : ℝ)]

/-- Definitional unfolding of `witnessTheta`. -/
lemma witnessTheta_def :
    witnessTheta = WithLp.toLp 2 ![0, 1, (1 / 16 : ℝ)] := by rfl

/-- Coordinate evaluations of `witnessTheta`. -/
@[simp, grind =] lemma witnessTheta_zero : witnessTheta 0 = 0 := by rfl
@[simp, grind =] lemma witnessTheta_one : witnessTheta 1 = 1 := by rfl
@[simp, grind =] lemma witnessTheta_two : witnessTheta 2 = (1 / 16 : ℝ) := by rfl

/-- `witnessSigmaM` is symmetric. -/
theorem witnessSigmaM_isSymm : witnessSigmaM.IsSymm := by
  ext i j
  simp [eq_comm]

/-- `witnessSigmaM` is genuinely non-diagonal (`witnessSigmaM 0 1 = 1 / 8 ≠ 0`). -/
theorem witnessSigmaM_not_diagonal : witnessSigmaM 0 1 ≠ 0 := by
  norm_num

/-- `witnessSigmaM` is strictly positive definite. -/
theorem witnessSigmaM_posDef : witnessSigmaM.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr witnessSigmaM_isSymm) fun x hx ↦ ?_
  have hcalc : star x ⬝ᵥ (witnessSigmaM *ᵥ x) =
      ∑ i : Fin 8, x i ^ 2 + (1 / 8 : ℝ) * (∑ i : Fin 8, x i) ^ 2 := by
    have hmul : witnessSigmaM *ᵥ x = x + fun _ : Fin 8 ↦ (1 / 8 : ℝ) * ∑ j : Fin 8, x j := by
      ext i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, witnessSigmaM_apply, add_mul, ite_mul,
        one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
    rw [hmul, star_trivial, dotProduct_add]
    simp only [dotProduct, ← Finset.sum_mul, sq]
    ring
  rw [hcalc]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 8, x i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hsq_pos : 0 < ∑ i : Fin 8, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hnonneg : 0 ≤ (1 / 8 : ℝ) * (∑ i : Fin 8, x i) ^ 2 := by positivity
  linarith

/-- `witnessTheta` lies inside `gmrfSchurDomain witnessRho witnessSigmaM`. -/
theorem witnessTheta_mem_schurDomain :
    witnessTheta ∈ gmrfSchurDomain witnessRho witnessSigmaM := by
  rw [mem_gmrfSchurDomain_iff]
  have hmul : witnessSigmaM *ᵥ (fun _ : Fin 8 ↦ (1 / 10 : ℝ)) = witnessRho := by
    ext i
    simp only [Matrix.mulVec, dotProduct, witnessSigmaM_apply, witnessRho_apply, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hunit : IsUnit witnessSigmaM.det :=
    (Matrix.isUnit_iff_isUnit_det witnessSigmaM).mp witnessSigmaM_posDef.isUnit
  have hinv : witnessSigmaM⁻¹ *ᵥ witnessRho = fun _ : Fin 8 ↦ (1 / 10 : ℝ) := by
    calc witnessSigmaM⁻¹ *ᵥ witnessRho
        = witnessSigmaM⁻¹ *ᵥ (witnessSigmaM *ᵥ (fun _ : Fin 8 ↦ (1 / 10 : ℝ))) := by
          rw [hmul]
      _ = (witnessSigmaM⁻¹ * witnessSigmaM) *ᵥ (fun _ : Fin 8 ↦ (1 / 10 : ℝ)) := by
          rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ (fun _ : Fin 8 ↦ (1 / 10 : ℝ)) := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = fun _ : Fin 8 ↦ (1 / 10 : ℝ) := one_mulVec _
  rw [hinv]
  refine ⟨?_, ?_⟩
  · simp [dotProduct]
    norm_num
  · simp
    norm_num

/-- The `9 × 9` witness patch covariance `patchCovMatrix 1 witnessRho witnessSigmaM` is
positive definite. -/
theorem witnessPatchCov_posDef :
    (patchCovMatrix 1 witnessRho witnessSigmaM).PosDef := by
  have h := (gmrfSchurDomain_iff_patchCovMatrix_posDef witnessSigmaM_posDef
    witnessTheta).mp witnessTheta_mem_schurDomain
  simpa using h.1

/-- The Fisher metric matrix evaluated at the non-diagonal `Fin 8` witness is positive
definite. -/
theorem witnessFisherMatrix_posDef :
    (gmrfFisherMatrix (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
      (matEntrySum witnessSigmaM) witnessTheta).PosDef :=
  gmrfFisherMatrix_posDef_of_mem_schurDomain witnessSigmaM_posDef witnessTheta_mem_schurDomain

/-- The continuous bilinear Fisher metric form evaluated at the non-diagonal `Fin 8` witness is
coercive. -/
theorem witnessFisherBilin_isCoercive :
    IsCoercive (gmrfFisherBilin (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
      (matEntrySum witnessSigmaM) witnessTheta) :=
  isCoercive_gmrfFisherBilin witnessFisherMatrix_posDef

/-- Every nonzero tangent vector at `witnessTheta` has strictly positive Fisher squared length. -/
theorem witnessFisherBilin_self_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < gmrfFisherBilin (Fintype.card (Fin 8)) (vecEntrySum witnessRho)
      (matEntrySum witnessSigmaM) witnessTheta v v :=
  witnessFisherBilin_isCoercive.apply_self_pos hv

end NonDiagonalWitness

end Papers.arxiv_2111_03905
