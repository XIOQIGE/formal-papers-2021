module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Filoche, Svitlana Mayboroda, Terence
   Tao, "The effective potential of an $M$-matrix", arXiv:2101.01672,
   https://arxiv.org/abs/2101.01672, DOI: https://doi.org/10.1063/5.0042629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Effective Potentials, Agmon Pseudometrics, Landscapes, and Local Eigenvectors for Z-Matrices

Foundational definitions and algebraic/metric properties for eigenvector localization of real
symmetric Z-matrices and nonsingular M-matrices (`arXiv:2101.01672`):

1. **Effective potentials and Agmon-type pseudometrics**: the effective potential
   `effectivePotential`, shifted potential `shiftedPotential`, potential well set
   `wellSet`, edge weight `agmonEdgeWeight`, path-infimum pseudometric
   `agmonDist` (including symmetry, triangle inequality, largest-pseudometric universality,
   finiteness under block irreducibility, and permutation relabeling invariance), point-to-set
   distance `agmonSetDist`, set-to-set separation `agmonSetSep`, and extended-real
   exponential weight `agmonExp`.
2. **Connectivity, entry bounds, landscape vector, and spectral shift**: off-diagonal row/column
   connectivity `HasConnectivityAtMost`, global and cut entrywise maxima `maxEntryAbs`
   and `cutMaxEntryAbs`, the equivalence
   `isStieltjes_iff_isSymm_and_isNonsingularMMatrix`, strict positivity and
   effective-potential reciprocality of `landscape`, and the scalar identity shift
   `isNonsingularMMatrix_add_smul_one_of_pos_shift` turning any real symmetric Z-matrix into
   a symmetric nonsingular M-matrix with identical eigenvectors.
3. **Coordinate projections and local eigenvectors**: diagonal indicator matrix `projDiag`,
   Euclidean vector restriction `restrictVec`, principal zero-extended restriction
   `restrictMatrix`, the local eigenvector predicate `IsLocalEigenvector`, and the
   local eigenspace submodule `localEigenspace`.

## Main declarations

* `Papers.arxiv_2101_01672.effectivePotential`,
  `Papers.arxiv_2101_01672.effectivePotential_def`,
  `Papers.arxiv_2101_01672.effectivePotential_apply`,
  `Papers.arxiv_2101_01672.effectivePotential_submatrix_equiv`,
  `Papers.arxiv_2101_01672.shiftedPotential`,
  `Papers.arxiv_2101_01672.shiftedPotential_def`,
  `Papers.arxiv_2101_01672.shiftedPotential_apply`,
  `Papers.arxiv_2101_01672.shiftedPotential_nonneg`,
  `Papers.arxiv_2101_01672.shiftedPotential_submatrix_equiv`,
  `Papers.arxiv_2101_01672.wellSet`, `Papers.arxiv_2101_01672.wellSet_def`,
  `Papers.arxiv_2101_01672.mem_wellSet_iff`,
  `Papers.arxiv_2101_01672.wellSet_eq_setOf_le`,
  `Papers.arxiv_2101_01672.notMem_wellSet_iff`,
  `Papers.arxiv_2101_01672.shiftedPotential_eq_zero_iff`,
  `Papers.arxiv_2101_01672.shiftedPotential_pos_iff`,
  `Papers.arxiv_2101_01672.shiftedPotential_eq_sub_of_notMem_wellSet`.
* `Papers.arxiv_2101_01672.agmonEdgeWeight`,
  `Papers.arxiv_2101_01672.agmonEdgeWeight_def`,
  `Papers.arxiv_2101_01672.agmonEdgeWeight_ne_top`,
  `Papers.arxiv_2101_01672.agmonEdgeWeight_symm`,
  `Papers.arxiv_2101_01672.agmonEdgeWeight_eq_zero_of_mem_wellSet_left`,
  `Papers.arxiv_2101_01672.agmonEdgeWeight_eq_zero_of_mem_wellSet_right`,
  `Papers.arxiv_2101_01672.agmonEdgeWeight_submatrix_equiv`.
* `Papers.arxiv_2101_01672.agmonDist`, `Papers.arxiv_2101_01672.agmonDist_def`,
  `Papers.arxiv_2101_01672.agmonDist_self`, `Papers.arxiv_2101_01672.agmonDist_comm`,
  `Papers.arxiv_2101_01672.agmonDist_triangle`,
  `Papers.arxiv_2101_01672.agmonDist_le_agmonEdgeWeight`,
  `Papers.arxiv_2101_01672.agmonDist_le_of_apply_ne_zero`,
  `Papers.arxiv_2101_01672.le_agmonDist_of_edge_le`,
  `Papers.arxiv_2101_01672.agmonDist_ne_top_of_isBlockIrreducible`,
  `Papers.arxiv_2101_01672.agmonDist_submatrix_equiv`.
* `Papers.arxiv_2101_01672.agmonSetDist`,
  `Papers.arxiv_2101_01672.agmonSetDist_def`,
  `Papers.arxiv_2101_01672.agmonSetDist_empty`,
  `Papers.arxiv_2101_01672.agmonSetDist_le_of_mem`,
  `Papers.arxiv_2101_01672.agmonSetDist_eq_zero_of_mem`,
  `Papers.arxiv_2101_01672.le_agmonSetDist_iff`,
  `Papers.arxiv_2101_01672.exists_mem_agmonSetDist_eq`,
  `Papers.arxiv_2101_01672.agmonSetDist_le_agmonDist_add`,
  `Papers.arxiv_2101_01672.agmonSetDist_anti`, `Papers.arxiv_2101_01672.agmonSetSep`,
  `Papers.arxiv_2101_01672.agmonSetSep_def`,
  `Papers.arxiv_2101_01672.le_agmonSetSep_iff`,
  `Papers.arxiv_2101_01672.agmonSetSep_le_agmonSetDist`,
  `Papers.arxiv_2101_01672.agmonSetSep_le_agmonDist`,
  `Papers.arxiv_2101_01672.agmonSetSep_comm`.
* `Papers.arxiv_2101_01672.agmonExp`, `Papers.arxiv_2101_01672.agmonExp_def`,
  `Papers.arxiv_2101_01672.agmonExp_coe`, `Papers.arxiv_2101_01672.agmonExp_ofReal`,
  `Papers.arxiv_2101_01672.agmonExp_zero_right`,
  `Papers.arxiv_2101_01672.agmonExp_top_of_pos`,
  `Papers.arxiv_2101_01672.agmonExp_ne_top_of_ne_top`,
  `Papers.arxiv_2101_01672.agmonExp_mono_right`.
* `Papers.arxiv_2101_01672.HasConnectivityAtMost`,
  `Papers.arxiv_2101_01672.hasConnectivityAtMost_def`,
  `Papers.arxiv_2101_01672.hasConnectivityAtMost_iff_of_isSymm`,
  `Papers.arxiv_2101_01672.HasConnectivityAtMost.card_row_filter_le`,
  `Papers.arxiv_2101_01672.HasConnectivityAtMost.card_col_filter_le`,
  `Papers.arxiv_2101_01672.HasConnectivityAtMost.mono`,
  `Papers.arxiv_2101_01672.HasConnectivityAtMost.submatrix_equiv`,
  `Papers.arxiv_2101_01672.maxEntryAbs`, `Papers.arxiv_2101_01672.maxEntryAbs_def`,
  `Papers.arxiv_2101_01672.maxEntryAbs_nonneg`,
  `Papers.arxiv_2101_01672.abs_apply_le_maxEntryAbs`,
  `Papers.arxiv_2101_01672.maxEntryAbs_le_iff`,
  `Papers.arxiv_2101_01672.cutMaxEntryAbs`,
  `Papers.arxiv_2101_01672.cutMaxEntryAbs_def`,
  `Papers.arxiv_2101_01672.cutMaxEntryAbs_nonneg`,
  `Papers.arxiv_2101_01672.abs_apply_le_cutMaxEntryAbs`,
  `Papers.arxiv_2101_01672.cutMaxEntryAbs_le_maxEntryAbs`.
* `Papers.arxiv_2101_01672.isStieltjes_iff_isSymm_and_isNonsingularMMatrix`,
  `Papers.arxiv_2101_01672.isStieltjes_of_isNonsingularMMatrix`,
  `Papers.arxiv_2101_01672.landscape`, `Papers.arxiv_2101_01672.landscape_def`,
  `Papers.arxiv_2101_01672.landscape_pos`, `Papers.arxiv_2101_01672.mulVec_landscape`,
  `Papers.arxiv_2101_01672.effectivePotential_landscape`,
  `Papers.arxiv_2101_01672.isNonsingularMMatrix_add_smul_one_of_pos_shift`.
* `Papers.arxiv_2101_01672.projDiag`, `Papers.arxiv_2101_01672.projDiag_def`,
  `Papers.arxiv_2101_01672.projDiag_apply`,
  `Papers.arxiv_2101_01672.projDiag_apply_of_mem`,
  `Papers.arxiv_2101_01672.projDiag_apply_of_notMem`,
  `Papers.arxiv_2101_01672.projDiag_apply_ne`, `Papers.arxiv_2101_01672.projDiag_empty`,
  `Papers.arxiv_2101_01672.projDiag_univ`, `Papers.arxiv_2101_01672.projDiag_isSymm`,
  `Papers.arxiv_2101_01672.projDiag_mul_self`, `Papers.arxiv_2101_01672.restrictVec`,
  `Papers.arxiv_2101_01672.restrictVec_def`,
  `Papers.arxiv_2101_01672.restrictVec_ofLp_of_mem`,
  `Papers.arxiv_2101_01672.restrictVec_ofLp_of_notMem`,
  `Papers.arxiv_2101_01672.restrictVec_idem`,
  `Papers.arxiv_2101_01672.norm_restrictVec_sq`,
  `Papers.arxiv_2101_01672.restrictMatrix`,
  `Papers.arxiv_2101_01672.restrictMatrix_def`,
  `Papers.arxiv_2101_01672.restrictMatrix_isSymm`,
  `Papers.arxiv_2101_01672.restrictMatrix_apply`,
  `Papers.arxiv_2101_01672.restrictMatrix_univ`,
  `Papers.arxiv_2101_01672.IsLocalEigenvector`,
  `Papers.arxiv_2101_01672.isLocalEigenvector_def`,
  `Papers.arxiv_2101_01672.isLocalEigenvector_iff`,
  `Papers.arxiv_2101_01672.isLocalEigenvector_univ_iff`,
  `Papers.arxiv_2101_01672.IsLocalEigenvector.ofLp_eq_zero_of_notMem`,
  `Papers.arxiv_2101_01672.IsLocalEigenvector.mulVec_apply_of_mem`,
  `Papers.arxiv_2101_01672.IsLocalEigenvector.zero`,
  `Papers.arxiv_2101_01672.localEigenspace`,
  `Papers.arxiv_2101_01672.localEigenspace_def`,
  `Papers.arxiv_2101_01672.mem_localEigenspace_iff`.

## Source correspondence

Corresponds to `Filoche-Mayboroda-Tao-arXiv-v2.tex`:
* `` (``, ``, ``):
  `effectivePotential`, `shiftedPotential`, `wellSet`,
  `agmonEdgeWeight`, `agmonDist`, `agmonDist_self`, `agmonDist_comm`,
  `agmonDist_triangle`, `agmonDist_le_agmonEdgeWeight`,
  `agmonDist_le_of_apply_ne_zero`, `le_agmonDist_of_edge_le`,
  `agmonDist_ne_top_of_isBlockIrreducible`, `agmonDist_submatrix_equiv`,
  `agmonSetDist`, `agmonSetSep`, `agmonExp`.
* Connectivity, entry bounds, and landscape preliminaries:
  `HasConnectivityAtMost`, `maxEntryAbs`, `cutMaxEntryAbs`,
  `isStieltjes_iff_isSymm_and_isNonsingularMMatrix`, `landscape`,
  `landscape_pos`, `mulVec_landscape`, `effectivePotential_landscape`.
* ``: `projDiag`, `restrictVec`, `restrictMatrix`,
  `IsLocalEigenvector`, `localEigenspace`.
* `` (positive-shift reduction to nonsingular M-matrices):
  `isNonsingularMMatrix_add_smul_one_of_pos_shift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01672

open scoped Matrix ENNReal NNReal
open Real Matrix

/-! ### 1. Effective potentials, potential wells, and the Agmon-type pseudometric -/

section AgmonDistance

variable {ι : Type*} [Fintype ι]

/-- The **effective potential** `i ↦ (A *ᵥ u) i / u i` associated to a square matrix `A` and a
vector `u`. -/
noncomputable def effectivePotential (A : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i ↦ (A *ᵥ u) i / u i

/-- Definitional expansion of `Papers.arxiv_2101_01672.effectivePotential`. -/
theorem effectivePotential_def (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    effectivePotential A u = fun i ↦ (A *ᵥ u) i / u i := by rfl

@[simp, grind =]
theorem effectivePotential_apply (A : Matrix ι ι ℝ) (u : ι → ℝ) (i : ι) :
    effectivePotential A u i = (A *ᵥ u) i / u i := by rfl

/-- Simultaneous permutation relabeling commutes with
`Papers.arxiv_2101_01672.effectivePotential`. -/
theorem effectivePotential_submatrix_equiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) (e : κ ≃ ι) (a : κ) :
    effectivePotential (A.submatrix e e) (u ∘ e) a = effectivePotential A u (e a) := by
  simp only [effectivePotential_apply, mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  rw [e.sum_comp fun j ↦ A (e a) j * u j]

/-- The **shifted effective potential** `i ↦ max (effectivePotential A u i - E) 0` above spectral
parameter `E`. -/
noncomputable def shiftedPotential (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) : ι → ℝ :=
  fun i ↦ max (effectivePotential A u i - E) 0

/-- Definitional expansion of `Papers.arxiv_2101_01672.shiftedPotential`. -/
theorem shiftedPotential_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) :
    shiftedPotential A u E = fun i ↦ max (effectivePotential A u i - E) 0 := by rfl

@[simp, grind =]
theorem shiftedPotential_apply (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) :
    shiftedPotential A u E i = max (effectivePotential A u i - E) 0 := by rfl

/-- Every coordinate of `Papers.arxiv_2101_01672.shiftedPotential` is nonnegative. -/
theorem shiftedPotential_nonneg (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) :
    0 ≤ shiftedPotential A u E i := le_max_right _ _

/-- Simultaneous permutation relabeling commutes with
`Papers.arxiv_2101_01672.shiftedPotential`. -/
theorem shiftedPotential_submatrix_equiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (e : κ ≃ ι) (a : κ) :
    shiftedPotential (A.submatrix e e) (u ∘ e) E a = shiftedPotential A u E (e a) := by
  rw [shiftedPotential_apply, shiftedPotential_apply, effectivePotential_submatrix_equiv]

/-- The **potential well set** `{i | shiftedPotential A u E i = 0}` at energy threshold `E`. -/
def wellSet (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) : Set ι :=
  {i | shiftedPotential A u E i = 0}

/-- Definitional expansion of `Papers.arxiv_2101_01672.wellSet`. -/
theorem wellSet_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) :
    wellSet A u E = {i | shiftedPotential A u E i = 0} := by rfl

@[simp, grind =]
theorem mem_wellSet_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι} :
    i ∈ wellSet A u E ↔ effectivePotential A u i ≤ E := by simp [wellSet, shiftedPotential]

/-- Explicit sublevel-set form `{i | (A *ᵥ u) i / u i ≤ E}` of
`Papers.arxiv_2101_01672.wellSet`. -/
theorem wellSet_eq_setOf_le (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) :
    wellSet A u E = {i | (A *ᵥ u) i / u i ≤ E} := by ext i; simp

/-- `i ∉ wellSet A u E` holds if and only if `E < effectivePotential A u i`. -/
theorem notMem_wellSet_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι} :
    i ∉ wellSet A u E ↔ E < effectivePotential A u i := by simp [not_le]

/-- `Papers.arxiv_2101_01672.shiftedPotential A u E i = 0` holds if and only if
`i ∈ wellSet A u E`. -/
theorem shiftedPotential_eq_zero_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι} :
    shiftedPotential A u E i = 0 ↔ i ∈ wellSet A u E := by rfl

/-- `Papers.arxiv_2101_01672.shiftedPotential A u E i` is strictly positive if and only if
`i ∉ wellSet A u E`. -/
theorem shiftedPotential_pos_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι} :
    0 < shiftedPotential A u E i ↔ i ∉ wellSet A u E := by
  rw [← shiftedPotential_eq_zero_iff]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (shiftedPotential_nonneg A u E i) (Ne.symm h)⟩

/-- Outside `Papers.arxiv_2101_01672.wellSet A u E`, the shifted potential equals
`effectivePotential A u i - E`. -/
theorem shiftedPotential_eq_sub_of_notMem_wellSet {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι}
    (hi : i ∉ wellSet A u E) :
    shiftedPotential A u E i = effectivePotential A u i - E := by
  rw [shiftedPotential_apply, max_eq_left]
  exact sub_nonneg.mpr (notMem_wellSet_iff.mp hi).le

/-- Single-step **Agmon edge weight** between indices `i` and `j`, given by
`ENNReal.ofReal (log (1 + sqrt (sqrt (v i * v j) / |A i j|)))` for `v = shiftedPotential A u E`. -/
noncomputable def agmonEdgeWeight (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j : ι) : ℝ≥0∞ :=
  ENNReal.ofReal
    (log (1 + sqrt (sqrt (shiftedPotential A u E i * shiftedPotential A u E j) / |A i j|)))

/-- Definitional expansion of `Papers.arxiv_2101_01672.agmonEdgeWeight`. -/
theorem agmonEdgeWeight_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonEdgeWeight A u E i j = ENNReal.ofReal
      (log (1 + sqrt (sqrt (shiftedPotential A u E i * shiftedPotential A u E j) / |A i j|))) := by
  rfl

/-- Every Agmon edge weight is finite (`≠ ⊤`). -/
theorem agmonEdgeWeight_ne_top (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonEdgeWeight A u E i j ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- For a symmetric matrix `A`, `Papers.arxiv_2101_01672.agmonEdgeWeight` is symmetric in `i`
and `j`. -/
theorem agmonEdgeWeight_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonEdgeWeight A u E i j = agmonEdgeWeight A u E j i := by
  simp only [agmonEdgeWeight_def, mul_comm (shiftedPotential A u E i), hA.apply i j]

/-- An Agmon edge weight vanishes whenever its source index lies in
`Papers.arxiv_2101_01672.wellSet`. -/
theorem agmonEdgeWeight_eq_zero_of_mem_wellSet_left {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι}
    (hi : i ∈ wellSet A u E) (j : ι) :
    agmonEdgeWeight A u E i j = 0 := by
  rw [agmonEdgeWeight_def, shiftedPotential_eq_zero_iff.mpr hi, zero_mul, sqrt_zero, zero_div,
    sqrt_zero, add_zero, log_one, ENNReal.ofReal_zero]

/-- An Agmon edge weight vanishes whenever its target index lies in
`Papers.arxiv_2101_01672.wellSet`. -/
theorem agmonEdgeWeight_eq_zero_of_mem_wellSet_right {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ}
    (i : ι) {j : ι} (hj : j ∈ wellSet A u E) :
    agmonEdgeWeight A u E i j = 0 := by
  rw [agmonEdgeWeight_def, shiftedPotential_eq_zero_iff.mpr hj, mul_zero, sqrt_zero, zero_div,
    sqrt_zero, add_zero, log_one, ENNReal.ofReal_zero]

/-- Simultaneous permutation relabeling commutes with
`Papers.arxiv_2101_01672.agmonEdgeWeight`. -/
theorem agmonEdgeWeight_submatrix_equiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (e : κ ≃ ι) (a b : κ) :
    agmonEdgeWeight (A.submatrix e e) (u ∘ e) E a b = agmonEdgeWeight A u E (e a) (e b) := by
  simp only [agmonEdgeWeight_def, shiftedPotential_submatrix_equiv, submatrix_apply]

/-- The **Agmon distance** `agmonDist A u E i j` on `ι`, defined as the infimum in `ℝ≥0∞` of total
edge weights along finite walks `p : Fin (L + 1) → ι` from `i` to `j` traversing nonzero entries
`A (p ℓ.castSucc) (p ℓ.succ) ≠ 0`. -/
noncomputable def agmonDist (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j : ι) : ℝ≥0∞ :=
  sInf {w : ℝ≥0∞ | ∃ (L : ℕ) (p : Fin (L + 1) → ι),
    p 0 = i ∧ p (Fin.last L) = j ∧
    (∀ ℓ : Fin L, A (p ℓ.castSucc) (p ℓ.succ) ≠ 0) ∧
    w = ∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ)}

/-- Definitional expansion of `Papers.arxiv_2101_01672.agmonDist`. -/
theorem agmonDist_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonDist A u E i j =
      sInf {w : ℝ≥0∞ | ∃ (L : ℕ) (p : Fin (L + 1) → ι),
        p 0 = i ∧ p (Fin.last L) = j ∧
        (∀ ℓ : Fin L, A (p ℓ.castSucc) (p ℓ.succ) ≠ 0) ∧
        w = ∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ)} := by
  rfl

/-- Every vertex has zero Agmon distance to itself. -/
@[simp]
theorem agmonDist_self (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) :
    agmonDist A u E i i = 0 := by
  refine le_antisymm ?_ zero_le
  exact sInf_le ⟨0, fun _ ↦ i, rfl, rfl, fun ℓ ↦ Fin.elim0 ℓ, by simp⟩

private lemma agmonDist_comm_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonDist A u E j i ≤ agmonDist A u E i j := by
  refine le_sInf ?_
  rintro w ⟨L, p, hp0, hpL, hne, rfl⟩
  let q : Fin (L + 1) → ι := fun k ↦ p k.rev
  have hcast (ℓ : Fin L) : q ℓ.castSucc = p ℓ.rev.succ := by simp only [q, Fin.rev_castSucc]
  have hsucc (ℓ : Fin L) : q ℓ.succ = p ℓ.rev.castSucc := by simp only [q, Fin.rev_succ]
  refine sInf_le ⟨L, q, by simp [q, hpL], by simp [q, hp0], fun ℓ ↦ ?_, ?_⟩
  · rw [hcast, hsucc, hA.apply]; exact hne ℓ.rev
  · symm
    calc ∑ ℓ : Fin L, agmonEdgeWeight A u E (q ℓ.castSucc) (q ℓ.succ)
        = ∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.rev.castSucc) (p ℓ.rev.succ) :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [hcast, hsucc, agmonEdgeWeight_symm hA]
      _ = ∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ) :=
          Equiv.sum_comp Fin.revPerm fun ℓ ↦ agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ)

/-- Symmetry of `Papers.arxiv_2101_01672.agmonDist` when `A` is a symmetric matrix. -/
theorem agmonDist_comm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonDist A u E i j = agmonDist A u E j i :=
  le_antisymm (agmonDist_comm_le hA u E j i) (agmonDist_comm_le hA u E i j)

private lemma le_sInf_add_sInf_ennreal {c : ℝ≥0∞} {S₁ S₂ : Set ℝ≥0∞}
    (h : ∀ w₁ ∈ S₁, ∀ w₂ ∈ S₂, c ≤ w₁ + w₂) : c ≤ sInf S₁ + sInf S₂ := by
  rw [sInf_eq_iInf, sInf_eq_iInf, ENNReal.iInf_add]
  refine le_iInf fun w₁ ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hw₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun w₂ ↦ ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hw₂ ↦ h w₁ hw₁ w₂ hw₂

/-- Triangle inequality for `Papers.arxiv_2101_01672.agmonDist`. -/
theorem agmonDist_triangle (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j k : ι) :
    agmonDist A u E i k ≤ agmonDist A u E i j + agmonDist A u E j k := by
  refine le_sInf_add_sInf_ennreal ?_
  rintro _ ⟨L₁, p₁, hp₁0, hp₁L, hne₁, rfl⟩ _ ⟨L₂, p₂, hp₂0, hp₂L, hne₂, rfl⟩
  let p : Fin (L₁ + L₂ + 1) → ι := fun m ↦
    if hm : m.1 ≤ L₁ then p₁ ⟨m.1, Nat.lt_succ_of_le hm⟩
    else p₂ ⟨m.1 - L₁, by omega⟩
  have hp_left (m : Fin (L₁ + 1)) : p ⟨m.1, by omega⟩ = p₁ m := by
    simp [p, Nat.le_of_lt_succ m.2]
  have hp_right (m : Fin (L₂ + 1)) : p ⟨L₁ + m.1, by omega⟩ = p₂ m := by
    by_cases hm0 : m.1 = 0
    · have hm_eq : m = 0 := Fin.ext hm0
      subst hm_eq
      simp only [Fin.val_zero, Nat.add_zero, le_refl, ↓reduceDIte, p]
      exact hp₁L.trans hp₂0.symm
    · have hnot : ¬ L₁ + m.1 ≤ L₁ := by omega
      simp [p, hnot]
  have hcast_left (ℓ : Fin L₁) :
      p (Fin.castAdd L₂ ℓ).castSucc = p₁ ℓ.castSucc ∧
        p (Fin.castAdd L₂ ℓ).succ = p₁ ℓ.succ :=
    ⟨hp_left ℓ.castSucc, hp_left ℓ.succ⟩
  have hcast_right (ℓ : Fin L₂) :
      p (Fin.natAdd L₁ ℓ).castSucc = p₂ ℓ.castSucc ∧
        p (Fin.natAdd L₁ ℓ).succ = p₂ ℓ.succ := by
    refine ⟨hp_right ℓ.castSucc, ?_⟩
    have hidx : (Fin.natAdd L₁ ℓ).succ = ⟨L₁ + ℓ.succ.1, by omega⟩ :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hidx, hp_right]
  refine sInf_le ⟨L₁ + L₂, p, ?_, ?_, ?_, ?_⟩
  · exact (hp_left 0).trans hp₁0
  · have hlast : Fin.last (L₁ + L₂) = ⟨L₁ + (Fin.last L₂).1, by omega⟩ :=
      Fin.ext (by simp [Fin.last])
    rw [hlast, hp_right, hp₂L]
  · refine Fin.addCases (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)
    · rw [(hcast_left ℓ).1, (hcast_left ℓ).2]
      exact hne₁ ℓ
    · rw [(hcast_right ℓ).1, (hcast_right ℓ).2]
      exact hne₂ ℓ
  · symm
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [(hcast_left ℓ).1, (hcast_left ℓ).2]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [(hcast_right ℓ).1, (hcast_right ℓ).2]

/-- Whenever `A i j ≠ 0`, `Papers.arxiv_2101_01672.agmonDist A u E i j` is bounded above by the
single-step weight `Papers.arxiv_2101_01672.agmonEdgeWeight A u E i j`. -/
theorem agmonDist_le_agmonEdgeWeight {A : Matrix ι ι ℝ} (u : ι → ℝ) (E : ℝ) {i j : ι}
    (hij : A i j ≠ 0) :
    agmonDist A u E i j ≤ agmonEdgeWeight A u E i j := by
  refine sInf_le ⟨1, ![i, j], rfl, rfl, ?_, ?_⟩
  · intro ℓ
    rw [Subsingleton.elim ℓ 0]
    exact hij
  · simp

/-- Explicit logarithmic single-edge upper bound on `Papers.arxiv_2101_01672.agmonDist A u E i j`
when `A i j ≠ 0`. -/
theorem agmonDist_le_of_apply_ne_zero {A : Matrix ι ι ℝ} (u : ι → ℝ) (E : ℝ) {i j : ι}
    (hij : A i j ≠ 0) :
    agmonDist A u E i j ≤
      ENNReal.ofReal
        (log (1 + sqrt (sqrt (shiftedPotential A u E i * shiftedPotential A u E j) / |A i j|))) :=
  agmonDist_le_agmonEdgeWeight u E hij

/-- **Largest-pseudometric universal property of `Papers.arxiv_2101_01672.agmonDist`**: any
`ℝ≥0∞`-valued kernel `d` vanishing on the diagonal, satisfying the triangle inequality, and bounded
by `Papers.arxiv_2101_01672.agmonEdgeWeight` on nonzero entries of `A` satisfies
`d i j ≤ agmonDist A u E i j`. -/
theorem le_agmonDist_of_edge_le {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {d : ι → ι → ℝ≥0∞}
    (hself : ∀ i, d i i = 0)
    (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (hedge : ∀ i j, A i j ≠ 0 → d i j ≤ agmonEdgeWeight A u E i j)
    (i j : ι) :
    d i j ≤ agmonDist A u E i j := by
  have hwalk : ∀ (L : ℕ) (p : Fin (L + 1) → ι),
      (∀ ℓ : Fin L, A (p ℓ.castSucc) (p ℓ.succ) ≠ 0) →
      d (p 0) (p (Fin.last L)) ≤
        ∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ) := by
    intro L
    induction L with
    | zero =>
      intro p _
      simp [hself]
    | succ L ih =>
      intro p hne
      rw [Fin.sum_univ_castSucc]
      calc d (p 0) (p (Fin.last (L + 1)))
          ≤ d (p 0) (p (Fin.last L).castSucc) +
              d (p (Fin.last L).castSucc) (p (Fin.last L).succ) := by
            simpa [Fin.succ_last] using htri (p 0) (p (Fin.last L).castSucc) (p (Fin.last (L + 1)))
        _ ≤ (∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.castSucc.castSucc) (p ℓ.castSucc.succ)) +
              agmonEdgeWeight A u E (p (Fin.last L).castSucc) (p (Fin.last L).succ) := by
            gcongr
            · exact ih (fun k ↦ p k.castSucc) (fun ℓ ↦ hne ℓ.castSucc)
            · exact hedge _ _ (hne (Fin.last L))
  refine le_sInf ?_
  rintro w ⟨L, p, rfl, rfl, hne, rfl⟩
  exact hwalk L p hne

/-- For any block-irreducible matrix `A`, `Papers.arxiv_2101_01672.agmonDist A u E i j` is finite
(`≠ ⊤`) between all pairs of indices. -/
theorem agmonDist_ne_top_of_isBlockIrreducible {A : Matrix ι ι ℝ} (hA : A.IsBlockIrreducible)
    (u : ι → ℝ) (E : ℝ) (i j : ι) :
    agmonDist A u E i j ≠ ⊤ := by
  classical
  let s : Finset ι := Finset.univ.filter fun x ↦ agmonDist A u E x j ≠ ⊤
  have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp⟩
  by_contra hij
  have hi_not : i ∉ s := fun hi ↦ (Finset.mem_filter.mp hi).2 hij
  have hs_ne : s ≠ Finset.univ := fun huniv ↦ hi_not (huniv ▸ Finset.mem_univ i)
  obtain ⟨x, hx, y, hy, hxy⟩ := hA.exists_apply_ne_zero_of_nonempty_of_ne_univ ⟨j, hj⟩ hs_ne
  have hyj : agmonDist A u E y j < ⊤ := lt_top_iff_ne_top.mpr (Finset.mem_filter.mp hy).2
  have hxy_lt : agmonDist A u E x y < ⊤ :=
    (agmonDist_le_agmonEdgeWeight u E hxy).trans_lt
      (lt_top_iff_ne_top.mpr (agmonEdgeWeight_ne_top A u E x y))
  have hxj : agmonDist A u E x j ≠ ⊤ :=
    lt_top_iff_ne_top.mp
      ((agmonDist_triangle A u E x y j).trans_lt (ENNReal.add_lt_top.mpr ⟨hxy_lt, hyj⟩))
  exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxj⟩)

/-- **Permutation relabeling invariance of `Papers.arxiv_2101_01672.agmonDist`**: simultaneous
reindexing along an equivalence `e : κ ≃ ι` transforms `agmonDist` by `(a, b) ↦ (e a, e b)`. -/
theorem agmonDist_submatrix_equiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (e : κ ≃ ι) (a b : κ) :
    agmonDist (A.submatrix e e) (u ∘ e) E a b = agmonDist A u E (e a) (e b) := by
  rw [agmonDist_def, agmonDist_def]
  congr 1
  ext w
  constructor
  · rintro ⟨L, p, hp0, hpL, hne, rfl⟩
    refine ⟨L, e ∘ p, by simp [hp0], by simp [hpL], fun ℓ ↦ hne ℓ, ?_⟩
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact agmonEdgeWeight_submatrix_equiv A u E e (p ℓ.castSucc) (p ℓ.succ)
  · rintro ⟨L, q, hq0, hqL, hne, rfl⟩
    refine ⟨L, e.symm ∘ q, ?_, ?_, ?_, ?_⟩
    · simp [hq0]
    · simp [hqL]
    · intro ℓ
      simpa [submatrix_apply] using hne ℓ
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simpa using (agmonEdgeWeight_submatrix_equiv A u E e
        (e.symm (q ℓ.castSucc)) (e.symm (q ℓ.succ))).symm

/-- Point-to-set Agmon distance `inf_{j ∈ M} agmonDist A u E i j` (equal to `⊤` when `M = ∅`). -/
noncomputable def agmonSetDist (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) (M : Set ι) :
    ℝ≥0∞ :=
  sInf ((agmonDist A u E i) '' M)

/-- Definitional expansion of `Papers.arxiv_2101_01672.agmonSetDist`. -/
theorem agmonSetDist_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) (M : Set ι) :
    agmonSetDist A u E i M = sInf ((agmonDist A u E i) '' M) := by rfl

/-- Point-to-set Agmon distance to the empty set is `⊤`. -/
@[simp]
theorem agmonSetDist_empty (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) :
    agmonSetDist A u E i ∅ = ⊤ := by simp [agmonSetDist]

/-- Point-to-set Agmon distance is bounded above by the distance to any member of `M`. -/
theorem agmonSetDist_le_of_mem (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) {M : Set ι} {j : ι}
    (hj : j ∈ M) : agmonSetDist A u E i M ≤ agmonDist A u E i j :=
  sInf_le ⟨j, hj, rfl⟩

/-- If `i ∈ M`, then `Papers.arxiv_2101_01672.agmonSetDist A u E i M = 0`. -/
theorem agmonSetDist_eq_zero_of_mem (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) {i : ι} {M : Set ι}
    (hi : i ∈ M) : agmonSetDist A u E i M = 0 :=
  le_antisymm ((agmonSetDist_le_of_mem A u E i hi).trans_eq (agmonDist_self A u E i)) zero_le

/-- Lower-bound characterization of `Papers.arxiv_2101_01672.agmonSetDist`. -/
theorem le_agmonSetDist_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι} {M : Set ι}
    {c : ℝ≥0∞} : c ≤ agmonSetDist A u E i M ↔ ∀ j ∈ M, c ≤ agmonDist A u E i j := by
  simp [agmonSetDist, le_sInf_iff]

/-- On a finite index type `ι`, `Papers.arxiv_2101_01672.agmonSetDist A u E i M` to any nonempty
set `M` is attained at some `j ∈ M`. -/
theorem exists_mem_agmonSetDist_eq (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) {M : Set ι}
    (hM : M.Nonempty) : ∃ j ∈ M, agmonSetDist A u E i M = agmonDist A u E i j := by
  classical
  let s : Finset ι := M.toFinite.toFinset
  have hs : s.Nonempty := (Set.Finite.toFinset_nonempty M.toFinite).mpr hM
  obtain ⟨j, hjs, hjmin⟩ := s.exists_min_image (agmonDist A u E i) hs
  have hjM : j ∈ M := (Set.Finite.mem_toFinset M.toFinite).mp hjs
  refine ⟨j, hjM, le_antisymm (agmonSetDist_le_of_mem A u E i hjM) ?_⟩
  exact le_agmonSetDist_iff.mpr fun k hkM ↦
    hjmin k ((Set.Finite.mem_toFinset M.toFinite).mpr hkM)

/-- Triangle inequality for point-to-set Agmon distance. -/
theorem agmonSetDist_le_agmonDist_add (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i j : ι)
    (M : Set ι) : agmonSetDist A u E i M ≤ agmonDist A u E i j + agmonSetDist A u E j M := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp
  · obtain ⟨k, hkM, hjk⟩ := exists_mem_agmonSetDist_eq A u E j hM
    rw [hjk]; exact (agmonSetDist_le_of_mem A u E i hkM).trans (agmonDist_triangle A u E i j k)

/-- Antitonicity of `Papers.arxiv_2101_01672.agmonSetDist` in the target subset `M`. -/
theorem agmonSetDist_anti (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (i : ι) {M₁ M₂ : Set ι}
    (hM : M₁ ⊆ M₂) : agmonSetDist A u E i M₂ ≤ agmonSetDist A u E i M₁ :=
  sInf_le_sInf (Set.image_mono hM)

/-- Set-to-set Agmon separation `inf_{i ∈ K} agmonSetDist A u E i M` between subsets `K` and `M`. -/
noncomputable def agmonSetSep (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (K M : Set ι) : ℝ≥0∞ :=
  sInf ((fun i ↦ agmonSetDist A u E i M) '' K)

/-- Definitional expansion of `Papers.arxiv_2101_01672.agmonSetSep`. -/
theorem agmonSetSep_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) (K M : Set ι) :
    agmonSetSep A u E K M = sInf ((fun i ↦ agmonSetDist A u E i M) '' K) := by rfl

/-- Lower-bound characterization of `Papers.arxiv_2101_01672.agmonSetSep`. -/
theorem le_agmonSetSep_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {K M : Set ι} {c : ℝ≥0∞} :
    c ≤ agmonSetSep A u E K M ↔ ∀ i ∈ K, c ≤ agmonSetDist A u E i M := by
  simp [agmonSetSep, le_sInf_iff]

/-- Set-to-set separation is bounded above by the point-to-set distance from any `i ∈ K`. -/
theorem agmonSetSep_le_agmonSetDist (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) {K : Set ι}
    (M : Set ι) {i : ι} (hi : i ∈ K) : agmonSetSep A u E K M ≤ agmonSetDist A u E i M :=
  sInf_le ⟨i, hi, rfl⟩

/-- Set-to-set separation is bounded above by `agmonDist A u E i j` for any `i ∈ K` and `j ∈ M`. -/
theorem agmonSetSep_le_agmonDist (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) {K M : Set ι} {i j : ι}
    (hi : i ∈ K) (hj : j ∈ M) : agmonSetSep A u E K M ≤ agmonDist A u E i j :=
  (agmonSetSep_le_agmonSetDist A u E M hi).trans (agmonSetDist_le_of_mem A u E i hj)

/-- Symmetry of `Papers.arxiv_2101_01672.agmonSetSep` when `A` is symmetric. -/
theorem agmonSetSep_comm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u : ι → ℝ) (E : ℝ) (K M : Set ι) :
    agmonSetSep A u E K M = agmonSetSep A u E M K := by
  refine le_antisymm ?_ ?_
  · refine le_agmonSetSep_iff.mpr fun j hj ↦ le_agmonSetDist_iff.mpr fun i hi ↦ ?_
    rw [agmonDist_comm hA]; exact agmonSetSep_le_agmonDist A u E hi hj
  · refine le_agmonSetSep_iff.mpr fun i hi ↦ le_agmonSetDist_iff.mpr fun j hj ↦ ?_
    rw [agmonDist_comm hA]; exact agmonSetSep_le_agmonDist A u E hj hi

end AgmonDistance

section AgmonExp

/-- Extended-real exponential weight `d ↦ exp (c * d)` on `ℝ≥0∞`, extending continuously to `⊤`
as `⊤` for `c > 0`, `1` for `c = 0`, and `0` for `c < 0`. -/
noncomputable def agmonExp (c : ℝ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  d.recTopCoe (if 0 < c then ⊤ else if c = 0 then 1 else 0)
    (fun r : ℝ≥0 ↦ ENNReal.ofReal (exp (c * (r : ℝ))))

/-- Definitional expansion of `Papers.arxiv_2101_01672.agmonExp`. -/
theorem agmonExp_def (c : ℝ) (d : ℝ≥0∞) :
    agmonExp c d = d.recTopCoe (if 0 < c then ⊤ else if c = 0 then 1 else 0)
      (fun r : ℝ≥0 ↦ ENNReal.ofReal (exp (c * (r : ℝ)))) := by rfl

@[simp]
theorem agmonExp_coe (c : ℝ) (r : ℝ≥0) :
    agmonExp c (r : ℝ≥0∞) = ENNReal.ofReal (exp (c * (r : ℝ))) := by rfl

/-- Evaluation of `Papers.arxiv_2101_01672.agmonExp` on `ENNReal.ofReal x` for `0 ≤ x`. -/
theorem agmonExp_ofReal (c x : ℝ) (hx : 0 ≤ x) :
    agmonExp c (ENNReal.ofReal x) = ENNReal.ofReal (exp (c * x)) := by
  rw [ENNReal.ofReal, agmonExp_coe, Real.coe_toNNReal x hx]

@[simp]
theorem agmonExp_zero_right (c : ℝ) : agmonExp c 0 = 1 := by
  change agmonExp c ((0 : ℝ≥0) : ℝ≥0∞) = 1; rw [agmonExp_coe]; simp

/-- At `d = ⊤` with `0 < c`, `Papers.arxiv_2101_01672.agmonExp c ⊤ = ⊤`. -/
theorem agmonExp_top_of_pos {c : ℝ} (hc : 0 < c) : agmonExp c ⊤ = ⊤ := by simp [agmonExp, hc]

/-- Whenever `d ≠ ⊤`, `Papers.arxiv_2101_01672.agmonExp c d` is finite (`≠ ⊤`). -/
theorem agmonExp_ne_top_of_ne_top (c : ℝ) {d : ℝ≥0∞} (hd : d ≠ ⊤) : agmonExp c d ≠ ⊤ := by
  lift d to ℝ≥0 using hd; simp

/-- For `0 ≤ c`, `Papers.arxiv_2101_01672.agmonExp c` is monotone on `ℝ≥0∞`. -/
theorem agmonExp_mono_right {c : ℝ} (hc : 0 ≤ c) : Monotone (agmonExp c) := by
  intro d₁ d₂ hle
  cases d₁ with
  | top =>
    rw [top_le_iff.mp hle]
  | coe r₁ =>
    cases d₂ with
    | top =>
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simp [agmonExp]
      · rw [agmonExp_top_of_pos hc_pos]
        exact le_top
    | coe r₂ =>
      simp only [agmonExp_coe]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle)) hc

end AgmonExp

/-! ### 2. Off-diagonal connectivity, entry bounds, landscape vector, and spectral shift -/

section Connectivity

variable {ι : Type*} [Fintype ι]

/-- A square matrix `A` has **connectivity at most `Wc`** if every row and every column has at most
`Wc` nonzero off-diagonal entries. -/
def HasConnectivityAtMost (A : Matrix ι ι ℝ) (Wc : ℕ) : Prop := by
  classical
  exact (∀ i : ι, (Finset.univ.filter fun j : ι ↦ j ≠ i ∧ A i j ≠ 0).card ≤ Wc) ∧
    (∀ j : ι, (Finset.univ.filter fun i : ι ↦ i ≠ j ∧ A i j ≠ 0).card ≤ Wc)

/-- Definitional expansion of `Papers.arxiv_2101_01672.HasConnectivityAtMost`. -/
theorem hasConnectivityAtMost_def (A : Matrix ι ι ℝ) (Wc : ℕ) :
    HasConnectivityAtMost A Wc ↔
      (∀ i : ι, {j : ι | j ≠ i ∧ A i j ≠ 0}.ncard ≤ Wc) ∧
        (∀ j : ι, {i : ι | i ≠ j ∧ A i j ≠ 0}.ncard ≤ Wc) := by
  classical
  have hrow (i : ι) :
      (Finset.univ.filter fun j : ι ↦ j ≠ i ∧ A i j ≠ 0).card =
        {j : ι | j ≠ i ∧ A i j ≠ 0}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext j; simp
  have hcol (j : ι) :
      (Finset.univ.filter fun i : ι ↦ i ≠ j ∧ A i j ≠ 0).card =
        {i : ι | i ≠ j ∧ A i j ≠ 0}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  simp only [HasConnectivityAtMost, hrow, hcol]

/-- For a symmetric matrix `A`, `HasConnectivityAtMost A Wc` reduces to the row condition alone. -/
theorem hasConnectivityAtMost_iff_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) {Wc : ℕ} :
    HasConnectivityAtMost A Wc ↔ ∀ i : ι, {j : ι | j ≠ i ∧ A i j ≠ 0}.ncard ≤ Wc := by
  rw [hasConnectivityAtMost_def]
  refine ⟨fun h ↦ h.1, fun hrow ↦ ⟨hrow, fun j ↦ ?_⟩⟩
  have heq : {i : ι | i ≠ j ∧ A i j ≠ 0} = {i : ι | i ≠ j ∧ A j i ≠ 0} := by simp_rw [hA.apply _ j]
  rw [heq]; exact hrow j

/-- Monotonicity of `Papers.arxiv_2101_01672.HasConnectivityAtMost` in the bound `Wc`. -/
theorem HasConnectivityAtMost.mono {A : Matrix ι ι ℝ} {Wc₁ Wc₂ : ℕ}
    (hA : HasConnectivityAtMost A Wc₁) (hle : Wc₁ ≤ Wc₂) :
    HasConnectivityAtMost A Wc₂ := by
  rw [hasConnectivityAtMost_def] at hA ⊢
  exact ⟨fun i ↦ (hA.1 i).trans hle, fun j ↦ (hA.2 j).trans hle⟩

/-- Simultaneous permutation relabeling preserves
`Papers.arxiv_2101_01672.HasConnectivityAtMost`. -/
theorem HasConnectivityAtMost.submatrix_equiv {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ} {Wc : ℕ}
    (hA : HasConnectivityAtMost A Wc) (e : κ ≃ ι) :
    HasConnectivityAtMost (A.submatrix e e) Wc := by
  rw [hasConnectivityAtMost_def] at hA ⊢
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have himg : e '' {b : κ | b ≠ a ∧ (A.submatrix e e) a b ≠ 0} =
        {j : ι | j ≠ e a ∧ A (e a) j ≠ 0} := by
      ext j; constructor
      · rintro ⟨b, ⟨hb, hab⟩, rfl⟩; exact ⟨e.injective.ne hb, hab⟩
      · rintro ⟨hj, haj⟩
        exact ⟨e.symm j, ⟨fun h ↦ hj (by simpa using congrArg e h), by simpa using haj⟩,
          e.apply_symm_apply j⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg]; exact hA.1 (e a)
  · have himg : e '' {a : κ | a ≠ b ∧ (A.submatrix e e) a b ≠ 0} =
        {i : ι | i ≠ e b ∧ A i (e b) ≠ 0} := by
      ext i; constructor
      · rintro ⟨a, ⟨ha, hab⟩, rfl⟩; exact ⟨e.injective.ne ha, hab⟩
      · rintro ⟨hi, hib⟩
        exact ⟨e.symm i, ⟨fun h ↦ hi (by simpa using congrArg e h), by simpa using hib⟩,
          e.apply_symm_apply i⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg]; exact hA.2 (e b)

end Connectivity

section ConnectivityFinsetAndBounds

variable {ι : Type*} [Fintype ι]

/-- Row `Finset.filter` cardinality bound extracted from
`Papers.arxiv_2101_01672.HasConnectivityAtMost`. -/
theorem HasConnectivityAtMost.card_row_filter_le {A : Matrix ι ι ℝ} {Wc : ℕ}
    (hA : HasConnectivityAtMost A Wc) (i : ι)
    [DecidablePred fun j : ι ↦ j ≠ i ∧ A i j ≠ 0] :
    (Finset.univ.filter fun j : ι ↦ j ≠ i ∧ A i j ≠ 0).card ≤ Wc := by
  rw [hasConnectivityAtMost_def] at hA
  rw [← Set.ncard_coe_finset]
  have hset : ((Finset.univ.filter fun j : ι ↦ j ≠ i ∧ A i j ≠ 0 : Finset ι) : Set ι) =
      {j : ι | j ≠ i ∧ A i j ≠ 0} := by ext j; simp
  rw [hset]; exact hA.1 i

/-- Column `Finset.filter` cardinality bound extracted from
`Papers.arxiv_2101_01672.HasConnectivityAtMost`. -/
theorem HasConnectivityAtMost.card_col_filter_le {A : Matrix ι ι ℝ} {Wc : ℕ}
    (hA : HasConnectivityAtMost A Wc) (j : ι)
    [DecidablePred fun i : ι ↦ i ≠ j ∧ A i j ≠ 0] :
    (Finset.univ.filter fun i : ι ↦ i ≠ j ∧ A i j ≠ 0).card ≤ Wc := by
  rw [hasConnectivityAtMost_def] at hA
  rw [← Set.ncard_coe_finset]
  have hset : ((Finset.univ.filter fun i : ι ↦ i ≠ j ∧ A i j ≠ 0 : Finset ι) : Set ι) =
      {i : ι | i ≠ j ∧ A i j ≠ 0} := by ext i; simp
  rw [hset]; exact hA.2 j

/-- Maximum absolute value `max_{i, j} |A i j|` of all entries of `A` (equal to `0` on an empty
index type). -/
noncomputable def maxEntryAbs (A : Matrix ι ι ℝ) : ℝ :=
  ↑((Finset.univ ×ˢ Finset.univ).sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊)

/-- Definitional expansion of `Papers.arxiv_2101_01672.maxEntryAbs`. -/
theorem maxEntryAbs_def (A : Matrix ι ι ℝ) :
    maxEntryAbs A = ↑((Finset.univ ×ˢ Finset.univ).sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊) := by rfl

/-- `Papers.arxiv_2101_01672.maxEntryAbs` is nonnegative. -/
theorem maxEntryAbs_nonneg (A : Matrix ι ι ℝ) : 0 ≤ maxEntryAbs A := NNReal.coe_nonneg _

/-- Every entry of `A` has absolute value bounded by `maxEntryAbs A`. -/
theorem abs_apply_le_maxEntryAbs (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ maxEntryAbs A := by
  have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)) := by simp
  have hle := Finset.le_sup (f := fun p : ι × ι ↦ ‖A p.1 p.2‖₊) hmem
  exact (Real.norm_eq_abs (A i j)).symm.trans_le (NNReal.coe_le_coe.mpr hle)

/-- Upper-bound characterization of `Papers.arxiv_2101_01672.maxEntryAbs`. -/
theorem maxEntryAbs_le_iff {A : Matrix ι ι ℝ} {C : ℝ} :
    maxEntryAbs A ≤ C ↔ 0 ≤ C ∧ ∀ i j : ι, |A i j| ≤ C := by
  refine ⟨fun h ↦
      ⟨(maxEntryAbs_nonneg A).trans h, fun i j ↦ (abs_apply_le_maxEntryAbs A i j).trans h⟩,
    fun ⟨hC, hall⟩ ↦ ?_⟩
  lift C to ℝ≥0 using hC
  rw [maxEntryAbs_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun p _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact hall p.1 p.2

/-- Maximum absolute value `max_{i ∈ S, j ∉ S} |A i j|` across the cut from `S` to `Sᶜ`. -/
noncomputable def cutMaxEntryAbs (A : Matrix ι ι ℝ) (S : Set ι) : ℝ := by
  classical
  exact ↑((Finset.univ.filter (· ∈ S) ×ˢ Finset.univ.filter (· ∉ S)).sup
    fun p : ι × ι ↦ ‖A p.1 p.2‖₊)

/-- Definitional expansion of `Papers.arxiv_2101_01672.cutMaxEntryAbs`. -/
theorem cutMaxEntryAbs_def (A : Matrix ι ι ℝ) (S : Set ι) :
    cutMaxEntryAbs A S =
      (by
        classical
        exact ↑((Finset.univ.filter (· ∈ S) ×ˢ Finset.univ.filter (· ∉ S)).sup
          fun p : ι × ι ↦ ‖A p.1 p.2‖₊)) := by rfl

/-- `Papers.arxiv_2101_01672.cutMaxEntryAbs` is nonnegative. -/
theorem cutMaxEntryAbs_nonneg (A : Matrix ι ι ℝ) (S : Set ι) : 0 ≤ cutMaxEntryAbs A S := by
  classical exact NNReal.coe_nonneg _

/-- Any cross-cut entry `A i j` with `i ∈ S` and `j ∉ S` satisfies
`|A i j| ≤ cutMaxEntryAbs A S`. -/
theorem abs_apply_le_cutMaxEntryAbs (A : Matrix ι ι ℝ) {S : Set ι} {i j : ι}
    (hi : i ∈ S) (hj : j ∉ S) : |A i j| ≤ cutMaxEntryAbs A S := by
  classical
  have hmem : (i, j) ∈ Finset.univ.filter (· ∈ S) ×ˢ Finset.univ.filter (· ∉ S) := by simp [hi, hj]
  have hle := Finset.le_sup (f := fun p : ι × ι ↦ ‖A p.1 p.2‖₊) hmem
  exact (Real.norm_eq_abs (A i j)).symm.trans_le (NNReal.coe_le_coe.mpr hle)

/-- `Papers.arxiv_2101_01672.cutMaxEntryAbs A S` is bounded above by
`Papers.arxiv_2101_01672.maxEntryAbs A`. -/
theorem cutMaxEntryAbs_le_maxEntryAbs (A : Matrix ι ι ℝ) (S : Set ι) :
    cutMaxEntryAbs A S ≤ maxEntryAbs A := by
  classical exact NNReal.coe_le_coe.mpr (Finset.sup_mono (Finset.subset_univ _))

end ConnectivityFinsetAndBounds

section LandscapeAndShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equivalence between Stieltjes matrices and symmetric nonsingular M-matrices**: a real square
matrix `A` is a Stieltjes matrix if and only if it is symmetric and a nonsingular M-matrix. -/
theorem isStieltjes_iff_isSymm_and_isNonsingularMMatrix {A : Matrix ι ι ℝ} :
    A.IsStieltjes ↔ A.IsSymm ∧ A.IsNonsingularMMatrix := by
  constructor
  · intro hS
    exact ⟨hS.isSymm,
      isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
        ⟨hS.isZMatrix, isPMatrix_of_posDef hS.posDef⟩⟩
  · rintro ⟨hSymm, hM⟩
    obtain ⟨hZ, hP⟩ := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mp hM
    let hHerm : A.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
    rw [isStieltjes_iff_posDef]
    refine ⟨hZ, hHerm.posDef_iff_eigenvalues_pos.mpr fun j ↦ ?_⟩
    let v : ι → ℝ := ⇑(hHerm.eigenvectorBasis j)
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero j)
    obtain ⟨i, hpos⟩ := hP.exists_mul_mulVec_pos hv_ne
    have hAv : (A *ᵥ v) i = hHerm.eigenvalues j * v i :=
      congrFun (hHerm.mulVec_eigenvectorBasis j) i
    rw [hAv] at hpos
    have hpos' : 0 < hHerm.eigenvalues j * v i ^ 2 := by linarith
    exact pos_of_mul_pos_left hpos' (sq_nonneg (v i))

/-- Every symmetric nonsingular M-matrix is a Stieltjes matrix. -/
theorem isStieltjes_of_isNonsingularMMatrix {A : Matrix ι ι ℝ} (hM : A.IsNonsingularMMatrix)
    (hSymm : A.IsSymm) : A.IsStieltjes :=
  isStieltjes_iff_isSymm_and_isNonsingularMMatrix.mpr ⟨hSymm, hM⟩

/-- The **localization landscape** `A⁻¹ *ᵥ (fun _ ↦ 1)` solving `A *ᵥ u = 1`. -/
noncomputable def landscape (A : Matrix ι ι ℝ) : ι → ℝ := A⁻¹ *ᵥ (fun _ ↦ 1)

/-- Definitional expansion of `Papers.arxiv_2101_01672.landscape`. -/
theorem landscape_def (A : Matrix ι ι ℝ) : landscape A = A⁻¹ *ᵥ (fun _ ↦ 1) := by rfl

/-- Every coordinate of `Papers.arxiv_2101_01672.landscape A` is strictly positive when `A` is a
symmetric nonsingular M-matrix. -/
theorem landscape_pos {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hM : A.IsNonsingularMMatrix)
    (i : ι) : 0 < landscape A i := by
  have hS : A.IsStieltjes := isStieltjes_of_isNonsingularMMatrix hM hSymm
  have hsum : landscape A i = ∑ j : ι, A⁻¹ i j := by simp [landscape_def, mulVec, dotProduct]
  rw [hsum]
  exact lt_of_lt_of_le (hS.inv_diag_pos i)
    (Finset.single_le_sum (fun j _ ↦ hS.inv_apply_nonneg i j) (Finset.mem_univ i))

/-- For a symmetric nonsingular M-matrix `A`, `A *ᵥ landscape A = fun _ ↦ 1`. -/
theorem mulVec_landscape {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hM : A.IsNonsingularMMatrix) :
    A *ᵥ landscape A = fun _ ↦ 1 := by
  have hS : A.IsStieltjes := isStieltjes_of_isNonsingularMMatrix hM hSymm
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hS.isUnit
  rw [landscape_def, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]

/-- For a symmetric nonsingular M-matrix `A`, the effective potential associated to
`Papers.arxiv_2101_01672.landscape A` is `(landscape A i)⁻¹` at each index `i`. -/
theorem effectivePotential_landscape {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hM : A.IsNonsingularMMatrix) (i : ι) :
    effectivePotential A (landscape A) i = (landscape A i)⁻¹ := by
  rw [effectivePotential_apply, mulVec_landscape hSymm hM, one_div]

/-- **Positive identity-shift reduction to nonsingular M-matrices**: for any symmetric Z-matrix
`A₀` and scalar `a : ℝ` making every shifted eigenvalue `eigenvalues j + a` strictly positive,
`A₀ + a • 1` is a symmetric nonsingular M-matrix whose eigenvectors with eigenvalue `E + a`
coincide with the eigenvectors of `A₀` with eigenvalue `E`. -/
theorem isNonsingularMMatrix_add_smul_one_of_pos_shift {A₀ : Matrix ι ι ℝ}
    (hSymm : A₀.IsSymm) (hZ : A₀.IsZMatrix) {a : ℝ}
    (ha : ∀ j : ι, 0 < (isHermitian_iff_isSymm.mpr hSymm).eigenvalues j + a) :
    (A₀ + a • (1 : Matrix ι ι ℝ)).IsSymm ∧
      (A₀ + a • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix ∧
      ∀ (φ : EuclideanSpace ℝ ι) (E : ℝ),
        toEuclideanLin (A₀ + a • 1) φ = (E + a) • φ ↔ toEuclideanLin A₀ φ = E • φ := by
  let B : Matrix ι ι ℝ := A₀ + a • (1 : Matrix ι ι ℝ)
  have hSymmB : B.IsSymm := by
    ext i j; simp [B, transpose_apply, hSymm.apply j i, Matrix.one_apply, eq_comm]
  have hZB : B.IsZMatrix := isZMatrix_iff.mpr fun i j hij ↦ by
    simpa [B, Matrix.one_apply_ne hij] using hZ.offDiag_nonpos hij
  have hLin (φ : EuclideanSpace ℝ ι) : toEuclideanLin B φ = toEuclideanLin A₀ φ + a • φ := by
    ext i; simp [B, toLpLin_apply]
  have hHerm₀ : A₀.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  have hHermB : B.IsHermitian := isHermitian_iff_isSymm.mpr hSymmB
  have hPosB : B.PosDef := by
    refine hHermB.posDef_iff_eigenvalues_pos.mpr fun k ↦ ?_
    let w : EuclideanSpace ℝ ι := hHermB.eigenvectorBasis k
    let μ : ℝ := hHermB.eigenvalues k
    have hw_ne : w ≠ 0 := hHermB.eigenvectorBasis.orthonormal.ne_zero k
    have hex : ∃ j : ι, @inner ℝ _ _ (hHerm₀.eigenvectorBasis j) w ≠ 0 := by
      by_contra hall; push Not at hall
      have hrepr : hHerm₀.eigenvectorBasis.repr w = 0 := by
        ext j; simp [OrthonormalBasis.repr_apply_apply, hall j]
      exact hw_ne (hHerm₀.eigenvectorBasis.repr.map_eq_zero_iff.mp hrepr)
    obtain ⟨j, hj⟩ := hex
    have hBw : toEuclideanLin B w = μ • w := by
      ext i; exact congrFun (hHermB.mulVec_eigenvectorBasis k) i
    have hA₀w : toEuclideanLin A₀ w = (μ - a) • w := by
      rw [hLin w] at hBw
      calc toEuclideanLin A₀ w = (toEuclideanLin A₀ w + a • w) - a • w := by abel
        _ = μ • w - a • w := by rw [hBw]
        _ = (μ - a) • w := (sub_smul μ a w).symm
    have hA₀bj : toEuclideanLin A₀ (hHerm₀.eigenvectorBasis j) =
        hHerm₀.eigenvalues j • hHerm₀.eigenvectorBasis j := by
      ext i; exact congrFun (hHerm₀.mulVec_eigenvectorBasis j) i
    have hsymm_ip := (isSymmetric_toEuclideanLin_iff.mpr hHerm₀) (hHerm₀.eigenvectorBasis j) w
    rw [hA₀bj, hA₀w, real_inner_smul_left, real_inner_smul_right] at hsymm_ip
    have heig : hHerm₀.eigenvalues j = μ - a := mul_right_cancel₀ hj hsymm_ip
    change 0 < μ; rw [show μ = hHerm₀.eigenvalues j + a by linarith]; exact ha j
  have hStB : B.IsStieltjes := isStieltjes_iff_posDef.mpr ⟨hZB, hPosB⟩
  refine ⟨hSymmB, (isStieltjes_iff_isSymm_and_isNonsingularMMatrix.mp hStB).2, fun φ E ↦ ?_⟩
  rw [hLin φ, add_smul, add_right_cancel_iff]

end LandscapeAndShift

/-! ### 3. Coordinate restrictions and local eigenvectors -/

section LocalEigenvectors

/-- Diagonal coordinate-projection matrix `diagonal (fun i ↦ if i ∈ M then 1 else 0)` onto a subset
`M : Set ι`. -/
noncomputable def projDiag {ι : Type*} [DecidableEq ι] (M : Set ι) : Matrix ι ι ℝ := by
  classical exact diagonal (fun i ↦ if i ∈ M then 1 else 0)

/-- Definitional expansion of `Papers.arxiv_2101_01672.projDiag`. -/
theorem projDiag_def {ι : Type*} [DecidableEq ι] (M : Set ι) :
    projDiag M = (by classical exact diagonal (fun i ↦ if i ∈ M then 1 else 0)) := by rfl

/-- Entrywise formula for `Papers.arxiv_2101_01672.projDiag M`. -/
theorem projDiag_apply {ι : Type*} [DecidableEq ι] (M : Set ι) [DecidablePred (· ∈ M)] (i j : ι) :
    projDiag M i j = if i = j ∧ i ∈ M then 1 else 0 := by
  classical
  by_cases hij : i = j <;> by_cases hi : i ∈ M <;> simp [projDiag, hij, hi]

/-- Diagonal entry of `Papers.arxiv_2101_01672.projDiag M` at `i ∈ M` is `1`. -/
@[simp, grind =]
theorem projDiag_apply_of_mem {ι : Type*} [DecidableEq ι] {M : Set ι} {i : ι} (hi : i ∈ M) :
    projDiag M i i = 1 := by
  classical
  simp [projDiag, hi]

/-- Diagonal entry of `Papers.arxiv_2101_01672.projDiag M` at `i ∉ M` is `0`. -/
@[simp, grind =]
theorem projDiag_apply_of_notMem {ι : Type*} [DecidableEq ι] {M : Set ι} {i : ι} (hi : i ∉ M) :
    projDiag M i i = 0 := by
  classical
  simp [projDiag, hi]

/-- Off-diagonal entries of `Papers.arxiv_2101_01672.projDiag M` vanish. -/
@[simp, grind =]
theorem projDiag_apply_ne {ι : Type*} [DecidableEq ι] (M : Set ι) {i j : ι} (hij : i ≠ j) :
    projDiag M i j = 0 := by
  classical
  simp [projDiag, hij]

/-- On `∅`, `Papers.arxiv_2101_01672.projDiag` is the zero matrix `0`. -/
@[simp]
theorem projDiag_empty {ι : Type*} [DecidableEq ι] : projDiag (∅ : Set ι) = 0 := by
  classical
  simp [projDiag]

/-- On `Set.univ`, `Papers.arxiv_2101_01672.projDiag` is the identity matrix `1`. -/
@[simp]
theorem projDiag_univ {ι : Type*} [DecidableEq ι] :
    projDiag (Set.univ : Set ι) = 1 := by
  classical
  simp [projDiag]

/-- `Papers.arxiv_2101_01672.projDiag M` is symmetric. -/
theorem projDiag_isSymm {ι : Type*} [DecidableEq ι] (M : Set ι) : (projDiag M).IsSymm := by
  classical exact isSymm_diagonal _

/-- `Papers.arxiv_2101_01672.projDiag M` is idempotent under matrix multiplication. -/
theorem projDiag_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Set ι) :
    projDiag M * projDiag M = projDiag M := by
  classical
  simp only [projDiag, diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i ∈ M <;> simp [hi]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate restriction `toEuclideanLin (projDiag M) φ` of `φ : EuclideanSpace ℝ ι` to `M`
(extended by `0` outside `M`). -/
noncomputable def restrictVec (M : Set ι) (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  toEuclideanLin (projDiag M) φ

/-- Definitional expansion of `Papers.arxiv_2101_01672.restrictVec`. -/
theorem restrictVec_def (M : Set ι) (φ : EuclideanSpace ℝ ι) :
    restrictVec M φ = toEuclideanLin (projDiag M) φ := by rfl

@[simp]
theorem restrictVec_ofLp_of_mem {M : Set ι} (φ : EuclideanSpace ℝ ι) {i : ι} (hi : i ∈ M) :
    (restrictVec M φ).ofLp i = φ.ofLp i := by
  classical simp [restrictVec, projDiag, toLpLin_apply, mulVec_diagonal, hi]

@[simp]
theorem restrictVec_ofLp_of_notMem {M : Set ι} (φ : EuclideanSpace ℝ ι) {i : ι} (hi : i ∉ M) :
    (restrictVec M φ).ofLp i = 0 := by
  classical simp [restrictVec, projDiag, toLpLin_apply, mulVec_diagonal, hi]

/-- Idempotence of `Papers.arxiv_2101_01672.restrictVec M`. -/
theorem restrictVec_idem (M : Set ι) (φ : EuclideanSpace ℝ ι) :
    restrictVec M (restrictVec M φ) = restrictVec M φ := by
  ext i; by_cases hi : i ∈ M <;> simp [hi]

/-- Squared Euclidean norm of `Papers.arxiv_2101_01672.restrictVec M φ` as the sum of squared
coordinates on `M`. -/
theorem norm_restrictVec_sq (M : Set ι) [DecidablePred (· ∈ M)] (φ : EuclideanSpace ℝ ι) :
    ‖restrictVec M φ‖ ^ 2 = ∑ i ∈ Finset.univ.filter (· ∈ M), (φ.ofLp i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
  have h1 : ∑ i ∈ Finset.univ.filter (· ∈ M), ((restrictVec M φ).ofLp i) ^ 2 =
      ∑ i ∈ Finset.univ.filter (· ∈ M), (φ.ofLp i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [restrictVec_ofLp_of_mem φ (Finset.mem_filter.mp hi).2]
  have h2 : ∑ i ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ M), ((restrictVec M φ).ofLp i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [restrictVec_ofLp_of_notMem φ (Finset.mem_filter.mp hi).2, sq, mul_zero]
  change (∑ i ∈ Finset.univ.filter (· ∈ M), ((restrictVec M φ).ofLp i) ^ 2) +
      (∑ i ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ M), ((restrictVec M φ).ofLp i) ^ 2) = _
  rw [h1, h2, add_zero]

/-- Zero-extended restriction `projDiag M * A * projDiag M` of a square matrix `A` to `M × M`. -/
noncomputable def restrictMatrix (A : Matrix ι ι ℝ) (M : Set ι) : Matrix ι ι ℝ :=
  projDiag M * A * projDiag M

/-- Definitional expansion of `Papers.arxiv_2101_01672.restrictMatrix`. -/
theorem restrictMatrix_def (A : Matrix ι ι ℝ) (M : Set ι) :
    restrictMatrix A M = projDiag M * A * projDiag M := by rfl

/-- Restricting a symmetric matrix `A` to `M` yields a symmetric matrix. -/
theorem restrictMatrix_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (M : Set ι) :
    (restrictMatrix A M).IsSymm := by
  rw [IsSymm, restrictMatrix_def, transpose_mul, transpose_mul, (projDiag_isSymm M).eq, hA.eq,
    Matrix.mul_assoc]

/-- Entrywise formula for `Papers.arxiv_2101_01672.restrictMatrix A M`. -/
theorem restrictMatrix_apply (A : Matrix ι ι ℝ) (M : Set ι) [DecidablePred (· ∈ M)] (i j : ι) :
    restrictMatrix A M i j = if i ∈ M ∧ j ∈ M then A i j else 0 := by
  classical
  simp only [restrictMatrix_def, projDiag, diagonal_mul, mul_diagonal]
  by_cases hi : i ∈ M <;> by_cases hj : j ∈ M <;> simp [hi, hj]

@[simp]
theorem restrictMatrix_univ (A : Matrix ι ι ℝ) : restrictMatrix A Set.univ = A := by
  simp [restrictMatrix]

/-- A vector `φ : EuclideanSpace ℝ ι` is a **local eigenvector** of `A` on `M` with eigenvalue `E`
if `restrictVec M φ = φ` and `toEuclideanLin (restrictMatrix A M) φ = E • φ`. -/
def IsLocalEigenvector (A : Matrix ι ι ℝ) (M : Set ι) (E : ℝ) (φ : EuclideanSpace ℝ ι) : Prop :=
  restrictVec M φ = φ ∧ toEuclideanLin (restrictMatrix A M) φ = E • φ

/-- Definitional expansion of `Papers.arxiv_2101_01672.IsLocalEigenvector`. -/
theorem isLocalEigenvector_def (A : Matrix ι ι ℝ) (M : Set ι) (E : ℝ) (φ : EuclideanSpace ℝ ι) :
    IsLocalEigenvector A M E φ ↔
      restrictVec M φ = φ ∧ toEuclideanLin (restrictMatrix A M) φ = E • φ := by rfl

@[simp, grind =]
theorem isLocalEigenvector_iff {A : Matrix ι ι ℝ} {M : Set ι} {E : ℝ} {φ : EuclideanSpace ℝ ι} :
    IsLocalEigenvector A M E φ ↔
      restrictVec M φ = φ ∧ toEuclideanLin (restrictMatrix A M) φ = E • φ := by rfl

@[simp]
theorem restrictVec_univ (φ : EuclideanSpace ℝ ι) : restrictVec Set.univ φ = φ := by
  ext i; simp

/-- Global eigenvector specialization: `IsLocalEigenvector A Set.univ E φ` holds iff
`toEuclideanLin A φ = E • φ`. -/
theorem isLocalEigenvector_univ_iff {A : Matrix ι ι ℝ} {E : ℝ} {φ : EuclideanSpace ℝ ι} :
    IsLocalEigenvector A Set.univ E φ ↔ toEuclideanLin A φ = E • φ := by
  simp

/-- Every local eigenvector of `A` on `M` vanishes outside `M`. -/
theorem IsLocalEigenvector.ofLp_eq_zero_of_notMem {A : Matrix ι ι ℝ} {M : Set ι} {E : ℝ}
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A M E φ) {i : ι} (hi : i ∉ M) :
    φ.ofLp i = 0 := by rw [← hφ.1, restrictVec_ofLp_of_notMem φ hi]

/-- Inside `M`, a local eigenvector `φ` satisfies `(A *ᵥ φ.ofLp) i = E * φ.ofLp i`. -/
theorem IsLocalEigenvector.mulVec_apply_of_mem {A : Matrix ι ι ℝ} {M : Set ι} {E : ℝ}
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A M E φ) {i : ι} (hi : i ∈ M) :
    (A *ᵥ φ.ofLp) i = E * φ.ofLp i := by
  classical
  have hproj : projDiag M *ᵥ φ.ofLp = φ.ofLp := by
    simpa [restrictVec, toLpLin_apply] using congrArg WithLp.ofLp hφ.1
  have heig : (restrictMatrix A M *ᵥ φ.ofLp) i = E * φ.ofLp i := by
    simpa [toLpLin_apply] using congrFun (congrArg WithLp.ofLp hφ.2) i
  rw [restrictMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hproj] at heig
  simpa [projDiag, mulVec_diagonal, hi] using heig

/-- The zero vector is a local eigenvector of `A` on `M` for every scalar `E`. -/
theorem IsLocalEigenvector.zero (A : Matrix ι ι ℝ) (M : Set ι) (E : ℝ) :
    IsLocalEigenvector A M E 0 := ⟨by simp [restrictVec], by simp⟩

/-- The submodule of all local eigenvectors of `A` on `M` with eigenvalue `E`. -/
noncomputable def localEigenspace (A : Matrix ι ι ℝ) (M : Set ι) (E : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {φ | IsLocalEigenvector A M E φ}
  zero_mem' := IsLocalEigenvector.zero A M E
  add_mem' {φ ψ} hφ hψ :=
    ⟨by rw [restrictVec_def, map_add, ← restrictVec_def, ← restrictVec_def, hφ.1, hψ.1],
     by rw [map_add, hφ.2, hψ.2, smul_add]⟩
  smul_mem' c {φ} hφ :=
    ⟨by rw [restrictVec_def, map_smul, ← restrictVec_def, hφ.1],
     by rw [map_smul, hφ.2, smul_comm]⟩

/-- Carrier characterization of `Papers.arxiv_2101_01672.localEigenspace`. -/
theorem localEigenspace_def (A : Matrix ι ι ℝ) (M : Set ι) (E : ℝ) :
    (localEigenspace A M E : Set (EuclideanSpace ℝ ι)) = {φ | IsLocalEigenvector A M E φ} := by
  rfl

@[simp]
theorem mem_localEigenspace_iff {A : Matrix ι ι ℝ} {M : Set ι} {E : ℝ} {φ : EuclideanSpace ℝ ι} :
    φ ∈ localEigenspace A M E ↔ IsLocalEigenvector A M E φ := by rfl

end LocalEigenvectors

end Papers.arxiv_2101_01672
