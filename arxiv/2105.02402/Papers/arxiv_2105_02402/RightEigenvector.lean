module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02402.Preliminaries
public import Papers.arxiv_2105_02402.SemisimpleProjection
public import Papers.arxiv_2105_02402.SpectralDichotomy
public import Papers.arxiv_2105_02402.SpectrumAndRightEigenvector

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Right Zero-Eigenvector Expression and Node-Balance Characterization

This module formalizes Section IV and Theorem 3 / repaired Lemma 2 of Section V and Section II-B
of `arXiv:2105.02402v1` under standard Lean axioms:

1. **Theorem 1 (Cramer's rule right eigenvector)**:
   Under a standard rooted split `G.IsStandardRootedSplit m hm` of a quasi-strongly connected
   signed digraph satisfying `C1 ∨ C2`, `cramerPhi` and `splitRightEigenvector` construct a right
   zero-eigenvector `ξ` spanning the 1-dimensional real and complex nullspaces of `G.laplacian`.
2. **Split left eigenvector and rank-1 spectral projector**:
   `splitLeftEigenvector` extends `IsStronglyConnected.leftZeroVec` by zero on non-rooted nodes,
   producing `IsZeroSpectralProjector G.laplacian (rankOneSpectralProjector ξ η)`.
3. **Theorem 3 and repaired Lemma 2**:
   For any quasi-strongly connected signed digraph satisfying `C1 ∨ C2` and any right
   zero-eigenvector `ξ` normalized to `|ξ r| = 1` on rooted nodes, `|ξ i| ≤ 1` everywhere,
   `G.IsStructurallyBalancedNode i ↔ |ξ i| = 1`, and
   `G.IsStructurallyUnbalancedNode i ↔ |ξ i| < 1`. This yields the repaired Lemma 2 equivalence
   `G.IsStructurallyBalanced ↔ ∀ i, G.IsStructurallyBalancedNode i` under quasi-strong
   connectivity.

## Main declarations

* `Papers.arxiv_2105_02402.SignedDigraph.cramerPhi`,
  `Papers.arxiv_2105_02402.SignedDigraph.splitRightEigenvector`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem1_splitRightEigenvector`.
* `Papers.arxiv_2105_02402.SignedDigraph.splitLeftEigenvector`,
  `Papers.arxiv_2105_02402.SignedDigraph.isZeroSpectralProjector_split`.
* `Papers.arxiv_2105_02402.SignedDigraph.theorem3_of_rightEigenvector`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem3_splitRightEigenvector`,
  `Papers.arxiv_2105_02402.SignedDigraph.IsQuasiStronglyConnected.exists_spectral_pair`.
* `Papers.arxiv_2105_02402.SignedDigraph.IsQuasiStronglyConnected.`
  `isStructurallyBalanced_iff_forall_isStructurallyBalancedNode`.

## Source correspondence

* Section IV (`duwen-v11.tex`, lines 311–421, Theorem 1, eqs. (8)–(9)): `cramerPhi`,
  `splitRightEigenvector`, `theorem1_splitRightEigenvector`.
* Section III (`duwen-v11.tex`, lines 290–304) and Section V (`duwen-v11.tex`, lines 468–478,
  Theorem 3): `splitLeftEigenvector`, `theorem3_of_rightEigenvector`,
  `theorem3_splitRightEigenvector`.
* Section II-B (`duwen-v11.tex`, lines 231–237, Lemma 2): repaired equivalence for
  quasi-strongly connected digraphs.

## Formalization Notes

* Lemma 2 (`duwen-v11.tex`, lines 231–237) holds on quasi-strongly connected digraphs (proved
  here), whereas disconnected digraphs need not be globally balanced when all nodes are balanced
  (`lemma2Counterexample` in `Preliminaries.lean`).
* Line 303 (`duwen-v11.tex`) omits balancing sign factors `σ_i` in `η_r`; `splitLeftEigenvector`
  uses `IsStronglyConnected.leftZeroVec` (with `σ_i`).
-/

public section

namespace Papers.arxiv_2105_02402

open scoped Matrix

namespace SignedDigraph

/-! ### Part 1: Cramer's Rule Right Eigenvector and Theorem 1 -/

section Theorem1Split

private lemma neg_cramer_det_div_eq_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0) (b : ι → ℝ) (j : ι) :
    -(M.updateCol j (-b)).det / M.det = (M⁻¹ *ᵥ b) j := by
  have hcramer : -(M.updateCol j (-b)).det = M.cramer b j := by
    rw [← Matrix.cramer_apply, map_neg, Pi.neg_apply, neg_neg]
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : M *ᵥ (M⁻¹ *ᵥ b) = M *ᵥ (M.det⁻¹ • M.cramer b) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hinj : M⁻¹ *ᵥ b = M.det⁻¹ • M.cramer b := by
    calc M⁻¹ *ᵥ b = (M⁻¹ * M) *ᵥ (M⁻¹ *ᵥ b) := by
            rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ (M⁻¹ *ᵥ b)) := (Matrix.mulVec_mulVec _ M⁻¹ M).symm
      _ = M⁻¹ *ᵥ (M *ᵥ (M.det⁻¹ • M.cramer b)) := by rw [hmul]
      _ = (M⁻¹ * M) *ᵥ (M.det⁻¹ • M.cramer b) := Matrix.mulVec_mulVec _ M⁻¹ M
      _ = M.det⁻¹ • M.cramer b := by
            rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  rw [hcramer, hinj, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

private lemma submatrix_mulVec_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (v : β → ℝ) :
    M.submatrix e e *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact e.sum_comp fun b ↦ M (e i) b * v b

/-- Cramer numerator matrix `Φ_j` in Theorem 1 (`duwen-v11.tex`, lines 328–332), obtained by
replacing column `j` of `L_{nr} + B` with `-A_{rnr} σ`. -/
@[expose] noncomputable def cramerPhi {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n)
    (σ : Fin m → ℝ) (j : Fin (n - m)) : Matrix (Fin (n - m)) (Fin (n - m)) ℝ :=
  ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).updateCol j
    (-(G.adjRnr m hm *ᵥ σ))

/-- Definitional unfolding of `SignedDigraph.cramerPhi`. -/
theorem cramerPhi_def {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n)
    (σ : Fin m → ℝ) (j : Fin (n - m)) :
    G.cramerPhi m hm σ j =
      ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).updateCol j
        (-(G.adjRnr m hm *ᵥ σ)) := rfl

/-- Explicit right zero-eigenvector `ξ = [ξ_r; ξ_{nr}]` constructed in Theorem 1 (eqs. (8)–(9)),
with rooted entries `σ` and non-rooted entries `-\det(Φ_j) / \det(L_{nr} + B)`. -/
@[expose] noncomputable def splitRightEigenvector {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) (σ : Fin m → ℝ) : Fin n → ℝ :=
  fun k ↦ (Sum.elim σ fun j ↦
    -(G.cramerPhi m hm σ j).det /
      ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).det)
    ((finSplitEquiv m hm).symm k)

/-- Evaluation of `splitRightEigenvector` on rooted indices `Sum.inl i`. -/
theorem splitRightEigenvector_inl {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) (σ : Fin m → ℝ) (i : Fin m) :
    G.splitRightEigenvector m hm σ (finSplitEquiv m hm (Sum.inl i)) = σ i := by
  dsimp only [splitRightEigenvector]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `splitRightEigenvector` on non-rooted indices `Sum.inr j`. -/
theorem splitRightEigenvector_inr {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) (σ : Fin m → ℝ) (j : Fin (n - m)) :
    G.splitRightEigenvector m hm σ (finSplitEquiv m hm (Sum.inr j)) =
      -(G.cramerPhi m hm σ j).det /
        ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).det := by
  dsimp only [splitRightEigenvector]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Split block vector representation of `splitRightEigenvector` when `L_{nr} + B` is
invertible. -/
theorem splitRightEigenvector_comp_finSplitEquiv {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ}
    {hm : m ≤ n} (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm)
    (σ : Fin m → ℝ) :
    G.splitRightEigenvector m hm σ ∘ finSplitEquiv m hm =
      Sum.elim σ (((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm)⁻¹ *ᵥ
        (G.adjRnr m hm *ᵥ σ)) := by
  have hdet_pos := (isHurwitzStable_neg_laplacianNr_add_inDegreeFromRoots hQSC hsplit).2
  ext (i | j)
  · exact G.splitRightEigenvector_inl m hm σ i
  · rw [Function.comp_apply, splitRightEigenvector_inr, Sum.elim_inr, cramerPhi_def]
    exact neg_cramer_det_div_eq_inv_mulVec _ hdet_pos.ne' _ j

/-- **Theorem 1 (Cramer's rule right eigenvector)**: under a standard rooted split of a
quasi-strongly connected signed digraph satisfying `C1 ∨ C2`, with balancing sign vector `σ` for
`G.rootedSubgraph m hm`, `ξ = G.splitRightEigenvector m hm σ` satisfies eqs. (8)–(9), `L *ᵥ ξ = 0`,
and spans both the real and complex right nullspaces of `G.laplacian`. -/
theorem theorem1_splitRightEigenvector {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ}
    {hm : m ≤ n} (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm)
    {σ : Fin m → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * (G.rootedSubgraph m hm).adjWeight i j * σ j =
      |(G.rootedSubgraph m hm).adjWeight i j|) :
    let ξ := G.splitRightEigenvector m hm σ
    let LnrB := (G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm
    0 < LnrB.det ∧
      (∀ i : Fin m, ξ (finSplitEquiv m hm (Sum.inl i)) = σ i) ∧
      (∀ j : Fin (n - m), ξ (finSplitEquiv m hm (Sum.inr j)) =
        -(G.cramerPhi m hm σ j).det / LnrB.det) ∧
      G.laplacian *ᵥ ξ = 0 ∧
      (∀ v : Fin n → ℝ, G.laplacian *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • ξ) ∧
      (∀ v : Fin n → ℂ, G.laplacian.map (algebraMap ℝ ℂ) *ᵥ v = 0 ↔
        ∃ c : ℂ, v = c • fun i ↦ (ξ i : ℂ)) := by
  dsimp only
  set ξ := G.splitRightEigenvector m hm σ
  set Lr := (G.rootedSubgraph m hm).laplacian
  set LnrB := (G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm
  have hLnrB_pos : 0 < LnrB.det :=
    (isHurwitzStable_neg_laplacianNr_add_inDegreeFromRoots hQSC hsplit).2
  have hunit : IsUnit LnrB.det := isUnit_iff_ne_zero.mpr hLnrB_pos.ne'
  have hSC_r : (G.rootedSubgraph m hm).IsStronglyConnected :=
    isStronglyConnected_rootedSubgraph hsplit
  have hLrσ : Lr *ᵥ σ = 0 := laplacian_mulVec_signVector_eq_zero hσ hbal
  have hcomp : ξ ∘ finSplitEquiv m hm = Sum.elim σ (LnrB⁻¹ *ᵥ (G.adjRnr m hm *ᵥ σ)) :=
    splitRightEigenvector_comp_finSplitEquiv hQSC hsplit σ
  have hLξ : G.laplacian *ᵥ ξ = 0 := by
    have hsub : (G.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm)) *ᵥ
        (ξ ∘ finSplitEquiv m hm) = 0 := by
      have hMM : LnrB *ᵥ (LnrB⁻¹ *ᵥ (G.adjRnr m hm *ᵥ σ)) = G.adjRnr m hm *ᵥ σ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv LnrB hunit, Matrix.one_mulVec]
      rw [laplacian_submatrix_finSplitEquiv hsplit, hcomp, Matrix.fromBlocks_mulVec]
      ext (i | j)
      · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
          Sum.elim_inl, Pi.zero_apply]
        exact congrFun hLrσ i
      · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Sum.elim_inr,
          Pi.zero_apply]
        rw [show ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm) *ᵥ
            (LnrB⁻¹ *ᵥ (G.adjRnr m hm *ᵥ σ)) = G.adjRnr m hm *ᵥ σ from hMM,
          neg_add_cancel, Pi.zero_apply]
    ext i
    have hi := congrFun hsub ((finSplitEquiv m hm).symm i)
    rw [submatrix_mulVec_equiv] at hi
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using hi
  have hkerR : ∀ v : Fin n → ℝ, G.laplacian *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • ξ := by
    intro v
    constructor
    · intro hv
      have hsub : (G.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm)) *ᵥ
          (v ∘ finSplitEquiv m hm) = 0 := by
        rw [submatrix_mulVec_equiv]
        ext x
        exact congrFun hv (finSplitEquiv m hm x)
      rw [laplacian_submatrix_finSplitEquiv hsplit] at hsub
      let vr : Fin m → ℝ := fun i ↦ v (finSplitEquiv m hm (Sum.inl i))
      let vnr : Fin (n - m) → ℝ := fun j ↦ v (finSplitEquiv m hm (Sum.inr j))
      have hv_split : v ∘ finSplitEquiv m hm = Sum.elim vr vnr := by
        ext (i | j) <;> rfl
      rw [hv_split, Matrix.fromBlocks_mulVec] at hsub
      have h1 : Lr *ᵥ vr = 0 := by
        ext i
        simpa [Matrix.zero_mulVec] using congrFun hsub (Sum.inl i)
      have h2 : -(G.adjRnr m hm *ᵥ vr) + LnrB *ᵥ vnr = 0 := by
        ext j
        simpa [Matrix.neg_mulVec] using congrFun hsub (Sum.inr j)
      obtain ⟨c, hvr⟩ := (hSC_r.laplacian_mulVec_eq_zero_iff hσ hbal vr).mp h1
      have hvnr : vnr = c • (LnrB⁻¹ *ᵥ (G.adjRnr m hm *ᵥ σ)) := by
        have hLnrB_vnr : LnrB *ᵥ vnr = c • (G.adjRnr m hm *ᵥ σ) := by
          rw [hvr, Matrix.mulVec_smul] at h2
          exact (eq_of_neg_add_eq_zero h2).symm
        calc vnr = (LnrB⁻¹ * LnrB) *ᵥ vnr := by
                rw [Matrix.nonsing_inv_mul LnrB hunit, Matrix.one_mulVec]
          _ = LnrB⁻¹ *ᵥ (LnrB *ᵥ vnr) := by rw [Matrix.mulVec_mulVec]
          _ = c • (LnrB⁻¹ *ᵥ (G.adjRnr m hm *ᵥ σ)) := by
                rw [hLnrB_vnr, Matrix.mulVec_smul]
      refine ⟨c, funext fun k ↦ ?_⟩
      have hk := congrFun hv_split ((finSplitEquiv m hm).symm k)
      have hkξ := congrFun hcomp ((finSplitEquiv m hm).symm k)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hk hkξ
      rw [hk, Pi.smul_apply, smul_eq_mul, hkξ, hvr, hvnr]
      cases (finSplitEquiv m hm).symm k <;> simp
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hLξ, smul_zero]
  have hkerC : ∀ v : Fin n → ℂ, G.laplacian.map (algebraMap ℝ ℂ) *ᵥ v = 0 ↔
      ∃ c : ℂ, v = c • fun i ↦ (ξ i : ℂ) := by
    intro v
    constructor
    · intro hv
      let ure : Fin n → ℝ := fun i ↦ (v i).re
      let uim : Fin n → ℝ := fun i ↦ (v i).im
      have hre : G.laplacian *ᵥ ure = 0 := by
        ext i
        simpa [ure, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
          Complex.re_sum, Complex.mul_re] using congrArg Complex.re (congrFun hv i)
      have him : G.laplacian *ᵥ uim = 0 := by
        ext i
        simpa [uim, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
          Complex.im_sum, Complex.mul_im] using congrArg Complex.im (congrFun hv i)
      obtain ⟨a, ha⟩ := (hkerR ure).mp hre
      obtain ⟨b, hb⟩ := (hkerR uim).mp him
      refine ⟨⟨a, b⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
      · simpa [ure] using congrFun ha i
      · simpa [uim] using congrFun hb i
    · rintro ⟨c, rfl⟩
      ext i
      have hi : (G.laplacian *ᵥ ξ) i = 0 := congrFun hLξ i
      have hiC : ((G.laplacian *ᵥ ξ) i : ℂ) = 0 := by exact_mod_cast hi
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hiC ⊢
      have hmul : (∑ j : Fin n, (G.laplacian i j : ℂ) * (c * (ξ j : ℂ))) =
          c * ((∑ j : Fin n, G.laplacian i j * ξ j : ℝ) : ℂ) := by
        calc ∑ j : Fin n, (G.laplacian i j : ℂ) * (c * (ξ j : ℂ))
          _ = ∑ j : Fin n, c * ((G.laplacian i j * ξ j : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
          _ = c * ((∑ j : Fin n, G.laplacian i j * ξ j : ℝ) : ℂ) := by
              rw [← Finset.mul_sum]; push_cast; rfl
      rw [hmul, hiC, mul_zero]
  exact ⟨hLnrB_pos, fun i ↦ G.splitRightEigenvector_inl m hm σ i,
    fun j ↦ G.splitRightEigenvector_inr m hm σ j, hLξ, hkerR, hkerC⟩

/-! ### Part 2: Split Left Eigenvector and Rank-1 Spectral Projector -/

/-- Explicit left zero-eigenvector `η = [η_r; 0]` under a standard rooted split with balancing
sign vector `σ` on `G.rootedSubgraph m hm`, where
`η_r i = σ i * (L_r).principalMinor (univ.erase i)`. -/
@[expose] noncomputable def splitLeftEigenvector {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) (σ : Fin m → ℝ) : Fin n → ℝ :=
  fun k ↦ (Sum.elim (IsStronglyConnected.leftZeroVec (G.rootedSubgraph m hm) σ)
      (0 : Fin (n - m) → ℝ))
    ((finSplitEquiv m hm).symm k)

/-- Evaluation of `splitLeftEigenvector` on rooted indices `Sum.inl i`. -/
theorem splitLeftEigenvector_inl {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) (σ : Fin m → ℝ) (i : Fin m) :
    G.splitLeftEigenvector m hm σ (finSplitEquiv m hm (Sum.inl i)) =
      IsStronglyConnected.leftZeroVec (G.rootedSubgraph m hm) σ i := by
  dsimp only [splitLeftEigenvector]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `splitLeftEigenvector` on non-rooted indices `Sum.inr j`. -/
theorem splitLeftEigenvector_inr {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) (σ : Fin m → ℝ) (j : Fin (n - m)) :
    G.splitLeftEigenvector m hm σ (finSplitEquiv m hm (Sum.inr j)) = 0 := by
  dsimp only [splitLeftEigenvector]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma vecMul_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) (M : Matrix β β ℝ) :
    (v ∘ e) ᵥ* M.submatrix e e = (v ᵥ* M) ∘ e := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact e.sum_comp fun a ↦ v a * M a (e j)

private lemma dotProduct_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (u v : β → ℝ) :
    (u ∘ e) ⬝ᵥ (v ∘ e) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp fun a ↦ u a * v a

/-- Properties of `splitLeftEigenvector`: `η ᵥ* L = 0`, `0 < η ⬝ᵥ ξ`, and the rank-1 matrix
`rankOneSpectralProjector ξ η` is the zero-spectral projector of `G.laplacian`. -/
theorem isZeroSpectralProjector_split {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ}
    {hm : m ≤ n} (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm)
    {σ : Fin m → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * (G.rootedSubgraph m hm).adjWeight i j * σ j =
      |(G.rootedSubgraph m hm).adjWeight i j|) :
    let ξ := G.splitRightEigenvector m hm σ
    let η := G.splitLeftEigenvector m hm σ
    η ᵥ* G.laplacian = 0 ∧
      0 < η ⬝ᵥ ξ ∧
      IsZeroSpectralProjector G.laplacian (rankOneSpectralProjector ξ η) := by
  dsimp only
  set ξ := G.splitRightEigenvector m hm σ
  set η := G.splitLeftEigenvector m hm σ
  have h1_le_m : 1 ≤ m := one_le_of_isQuasiStronglyConnected_of_isStandardRootedSplit hQSC hsplit
  have : Nonempty (Fin m) := ⟨⟨0, h1_le_m⟩⟩
  have hSC_r : (G.rootedSubgraph m hm).IsStronglyConnected :=
    isStronglyConnected_rootedSubgraph hsplit
  obtain ⟨hηr, hdot_pos_r, _⟩ := hSC_r.leftZeroVec_spec hσ hbal
  obtain ⟨_, _, _, hLξ, hkerR, _⟩ := theorem1_splitRightEigenvector hQSC hsplit hσ hbal
  have hη_comp : η ∘ finSplitEquiv m hm =
      Sum.elim (IsStronglyConnected.leftZeroVec (G.rootedSubgraph m hm) σ)
        (0 : Fin (n - m) → ℝ) := by
    ext (i | j)
    · exact G.splitLeftEigenvector_inl m hm σ i
    · exact G.splitLeftEigenvector_inr m hm σ j
  have hηL : η ᵥ* G.laplacian = 0 := by
    have hsub : (η ∘ finSplitEquiv m hm) ᵥ*
        (G.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm)) = 0 := by
      rw [laplacian_submatrix_finSplitEquiv hsplit, hη_comp, Matrix.vecMul_fromBlocks]
      ext (i | j)
      · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_vecMul, add_zero,
          Sum.elim_inl, Pi.zero_apply]
        exact congrFun hηr i
      · simp
    ext j
    have hj := congrFun hsub ((finSplitEquiv m hm).symm j)
    rw [vecMul_submatrix_equiv] at hj
    simpa [Equiv.apply_symm_apply] using hj
  have hξ_comp : ξ ∘ finSplitEquiv m hm =
      Sum.elim σ (fun j ↦ -(G.cramerPhi m hm σ j).det /
        ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).det) := by
    ext (i | j)
    · exact G.splitRightEigenvector_inl m hm σ i
    · exact G.splitRightEigenvector_inr m hm σ j
  have hdot_eq : η ⬝ᵥ ξ = IsStronglyConnected.leftZeroVec (G.rootedSubgraph m hm) σ ⬝ᵥ σ := by
    rw [← dotProduct_comp_equiv (finSplitEquiv m hm), hη_comp, hξ_comp]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
  have hdot_pos : 0 < η ⬝ᵥ ξ := hdot_eq ▸ hdot_pos_r
  refine ⟨hηL, hdot_pos, isZeroSpectralProjector_rankOne_of_real_ker hLξ hηL hdot_pos.ne'
    (fun z hz hzne ↦ G.re_pos_of_aeval_charpoly_eq_zero hz hzne) fun v hv ↦ (hkerR v).mp hv⟩

end Theorem1Split

/-! ### Part 3: Maximum-Modulus Bounds, Theorem 3, and Repaired Lemma 2 -/

section Theorem3AndLemma2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sign-vector nullspace balancing lemma**: on any finite signed digraph `H`, if a `±1` sign
vector `τ` satisfies `H.laplacian *ᵥ τ = 0`, then `τ` balances `H` edgewise and `H` is
structurally balanced. -/
theorem laplacian_mulVec_signVector_abs_eq {H : SignedDigraph V} {τ : V → ℝ}
    (hτ : IsSignVector τ) (hHτ : H.laplacian *ᵥ τ = 0) :
    (∀ i j, τ i * H.adjWeight i j * τ j = |H.adjWeight i j|) ∧ H.IsStructurallyBalanced := by
  have hbal : ∀ i j, τ i * H.adjWeight i j * τ j = |H.adjWeight i j| := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hsum_abs : ∑ k : V, |H.adjWeight i k| =
          ∑ k ∈ Finset.univ.erase i, |H.adjWeight i k| := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |H.adjWeight i k|) (Finset.mem_univ i),
          H.adjWeight_diag i, abs_zero, zero_add]
      have hoff : ∑ k ∈ Finset.univ.erase i, H.laplacian i k * τ k =
          -∑ k ∈ Finset.univ.erase i, H.adjWeight i k * τ k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [H.laplacian_offDiag (Finset.ne_of_mem_erase hk).symm, neg_mul]
      have hsub0 : τ i * (∑ k ∈ Finset.univ.erase i, |H.adjWeight i k|) * τ i -
          ∑ k ∈ Finset.univ.erase i, τ i * (H.adjWeight i k * τ k) = 0 := by
        have h0 := congrArg (fun x ↦ τ i * x) (congrFun hHτ i)
        rw [Pi.zero_apply, mul_zero, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
          (fun k ↦ H.laplacian i k * τ k) (Finset.mem_univ i), laplacian_diag, hsum_abs,
          hoff] at h0
        have hterm : ∑ k ∈ Finset.univ.erase i, τ i * (H.adjWeight i k * τ k) =
            τ i * ∑ k ∈ Finset.univ.erase i, H.adjWeight i k * τ k := by
          rw [Finset.mul_sum]
        rw [hterm]
        linear_combination h0
      have hrow : ∑ k ∈ Finset.univ.erase i, τ i * H.adjWeight i k * τ k =
          ∑ k ∈ Finset.univ.erase i, |H.adjWeight i k| := by
        have hlhs : τ i * (∑ k ∈ Finset.univ.erase i, |H.adjWeight i k|) * τ i =
            ∑ k ∈ Finset.univ.erase i, |H.adjWeight i k| := by
          calc τ i * (∑ k ∈ Finset.univ.erase i, |H.adjWeight i k|) * τ i
            _ = (τ i * τ i) * ∑ k ∈ Finset.univ.erase i, |H.adjWeight i k| := by ring
            _ = ∑ k ∈ Finset.univ.erase i, |H.adjWeight i k| := by rw [hτ.mul_self i, one_mul]
        rw [hlhs, sub_eq_zero] at hsub0
        calc ∑ k ∈ Finset.univ.erase i, τ i * H.adjWeight i k * τ k
          _ = ∑ k ∈ Finset.univ.erase i, τ i * (H.adjWeight i k * τ k) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k ∈ Finset.univ.erase i, |H.adjWeight i k| := hsub0.symm
      have hle_each : ∀ k ∈ Finset.univ.erase i, τ i * H.adjWeight i k * τ k ≤ |H.adjWeight i k| :=
        fun k _ ↦ by
          calc τ i * H.adjWeight i k * τ k ≤ |τ i * H.adjWeight i k * τ k| := le_abs_self _
            _ = |τ i| * |H.adjWeight i k| * |τ k| := by simp only [abs_mul]
            _ = |H.adjWeight i k| := by rw [hτ.abs_eq_one i, hτ.abs_eq_one k, one_mul, mul_one]
      have hdiff0 : ∑ k ∈ Finset.univ.erase i,
          (|H.adjWeight i k| - τ i * H.adjWeight i k * τ k) = 0 := by
        rw [Finset.sum_sub_distrib, hrow, sub_self]
      have hj_term :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ sub_nonneg.mpr (hle_each k hk)).mp
          hdiff0 j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      linarith
  exact ⟨hbal, H.isStructurallyBalanced_iff_exists_signVector.mpr ⟨τ, hτ, hbal⟩⟩

private lemma maxModulus_backward_step {H : SignedDigraph V} {v : V → ℝ}
    (hv : H.laplacian *ᵥ v = 0)
    {M : ℝ} (hle : ∀ k : V, |v k| ≤ M) {u w : V} (hwu : H.HasEdge u w) (hw : |v w| = M) :
    |v u| = M := by
  apply le_antisymm (hle u)
  by_contra! hlt
  have hrow : (∑ k : V, |H.adjWeight w k|) * v w =
      ∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k := by
    have h0 := congrFun hv w
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun k ↦ H.laplacian w k * v k) (Finset.mem_univ w), laplacian_diag] at h0
    have hoff : ∑ k ∈ Finset.univ.erase w, H.laplacian w k * v k =
        -∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [H.laplacian_offDiag (Finset.ne_of_mem_erase hk).symm, neg_mul]
    linarith
  have hsum_eq : ∑ k ∈ Finset.univ.erase w, |H.adjWeight w k| = ∑ k : V, |H.adjWeight w k| := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |H.adjWeight w k|) (Finset.mem_univ w),
      H.adjWeight_diag w, abs_zero, zero_add]
  have h1 : (∑ k ∈ Finset.univ.erase w, |H.adjWeight w k|) * M =
      |∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k| := by
    rw [hsum_eq, ← hrow, abs_mul, hw, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have h2 : |∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k| ≤
      ∑ k ∈ Finset.univ.erase w, |H.adjWeight w k| * |v k| := by
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun k ↦ H.adjWeight w k * v k) (Finset.univ.erase w)
  have hu_mem : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hwu.ne, Finset.mem_univ u⟩
  have h3 : ∑ k ∈ Finset.univ.erase w, |H.adjWeight w k| * |v k| <
      (∑ k ∈ Finset.univ.erase w, |H.adjWeight w k|) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (abs_nonneg _))
      ⟨u, hu_mem, mul_lt_mul_of_pos_left hlt (abs_pos.mpr hwu)⟩
  linarith

private lemma maxModulus_backward_reflTransGen {H : SignedDigraph V} {v : V → ℝ}
    (hv : H.laplacian *ᵥ v = 0) {M : ℝ} (hle : ∀ k : V, |v k| ≤ M) {u w : V}
    (huw : Relation.ReflTransGen H.HasEdge u w) (hw : |v w| = M) : |v u| = M := by
  induction huw using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head hbc _ ih => exact maxModulus_backward_step hv hle hbc ih

omit [DecidableEq V] in
private lemma sum_subtype_eq_univ_of_eq_zero {S : Set V} [Fintype S]
    (f : V → ℝ) (hf : ∀ x ∉ S, f x = 0) :
    (∑ k : S, f k.1) = ∑ k : V, f k := by
  classical
  have hcompl : (∑ k : V, f k) = (∑ k : S, f k.1) + ∑ k : (Sᶜ : Set V), f k.1 := by
    rw [← Equiv.sum_comp (Equiv.Set.sumCompl S) f, Fintype.sum_sum_type]
    rfl
  have hzero : (∑ k : (Sᶜ : Set V), f k.1) = 0 := Finset.sum_eq_zero fun k _ ↦ hf k.1 k.2
  rw [hzero, add_zero] at hcompl
  exact hcompl.symm

private lemma induce_laplacian_mulVec_of_hasNoExternalInEdges {G : SignedDigraph V} {S : Set V}
    [Fintype S] [DecidableEq S]
    (hclosed : G.HasNoExternalInEdges S) {v : V → ℝ} (hv : G.laplacian *ᵥ v = 0) :
    (G.induce S).laplacian *ᵥ (fun x : S ↦ v x.1) = 0 := by
  classical
  ext u
  have heq_row : ∑ k : S, |(G.induce S).adjWeight u k| = ∑ k : V, |G.adjWeight u.1 k| := by
    refine sum_subtype_eq_univ_of_eq_zero (fun k ↦ |G.adjWeight u.1 k|) fun k hk ↦ ?_
    have hk_edge : ¬ G.HasEdge k u.1 := hclosed k hk u.1 u.2
    rw [hasEdge_iff, not_not] at hk_edge
    simp [hk_edge]
  have hsum_full : ∑ k : S, (G.induce S).laplacian u k * v k.1 =
      ∑ k : V, G.laplacian u.1 k * v k := by
    calc ∑ k : S, (G.induce S).laplacian u k * v k.1
      _ = ∑ k : S, G.laplacian u.1 k.1 * v k.1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases huk : u = k
          · subst huk
            rw [G.laplacian_diag u.1, (G.induce S).laplacian_diag u, heq_row]
          · have huk' : u.1 ≠ k.1 := Subtype.coe_ne_coe.mpr huk
            rw [G.laplacian_offDiag huk', (G.induce S).laplacian_offDiag huk]
            rfl
      _ = ∑ k : V, G.laplacian u.1 k * v k := by
          refine sum_subtype_eq_univ_of_eq_zero (fun k ↦ G.laplacian u.1 k * v k) fun k hk ↦ ?_
          have hne : u.1 ≠ k := fun heq ↦ hk (heq ▸ u.2)
          have hk_edge : ¬ G.HasEdge k u.1 := hclosed k hk u.1 u.2
          rw [hasEdge_iff, not_not] at hk_edge
          simp [G.laplacian_offDiag hne, hk_edge]
  simpa [Matrix.mulVec, dotProduct, hsum_full] using congrFun hv u.1

/-- For any right zero-eigenvector `ξ` of `G.laplacian` normalized so `|ξ r| = 1` at some rooted
node `r`, every rooted node satisfies `|ξ w| = 1`, `ξ|_{G.rootedSet}` balances
`G.induce G.rootedSet`, and `|ξ i| ≤ 1` for all `i`. -/
theorem abs_le_one_of_laplacian_mulVec_eq_zero {G : SignedDigraph V}
    {ξ : V → ℝ} (hξ : G.laplacian *ᵥ ξ = 0)
    (hr_ex : ∃ r ∈ G.rootedSet, |ξ r| = 1) :
    (∀ w ∈ G.rootedSet, |ξ w| = 1) ∧ (∀ i : V, |ξ i| ≤ 1) := by
  classical
  have hNoExt_r : G.HasNoExternalInEdges G.rootedSet :=
    fun _ hj _ hi hji ↦ hj (G.rootedSet_mem_of_hasEdge hi hji)
  have hLr : (G.induce G.rootedSet).laplacian *ᵥ (fun x : G.rootedSet ↦ ξ x.1) = 0 :=
    induce_laplacian_mulVec_of_hasNoExternalInEdges hNoExt_r hξ
  obtain ⟨r₀, hr₀_mem, hr₀_abs⟩ := hr_ex
  have hr₀_ne : (fun x : G.rootedSet ↦ ξ x.1) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨r₀, hr₀_mem⟩
    simp [this] at hr₀_abs
  obtain ⟨M, σ, hMpos, hσ, hξ_r_eq, _⟩ :=
    (G.isStronglyConnected_induce_rootedSet).exists_signVector_of_laplacian_mulVec_eq_zero
      hLr hr₀_ne
  have hM1 : M = 1 := by
    have hval := congrFun hξ_r_eq ⟨r₀, hr₀_mem⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hval
    rw [hval, abs_mul, abs_of_pos hMpos, hσ.abs_eq_one ⟨r₀, hr₀_mem⟩, mul_one] at hr₀_abs
    exact hr₀_abs
  have hall_root : ∀ w ∈ G.rootedSet, |ξ w| = 1 := by
    intro w hw
    have hval := congrFun hξ_r_eq ⟨w, hw⟩
    simp only [Pi.smul_apply, smul_eq_mul, hM1, one_mul] at hval
    rw [hval, hσ.abs_eq_one]
  have hall_le : ∀ i : V, |ξ i| ≤ 1 := by
    have : Nonempty V := ⟨r₀⟩
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ |ξ i|) Finset.univ_nonempty
    by_contra! hnot
    obtain ⟨i₁, hi₁⟩ := hnot
    have hMgt : 1 < |ξ i₀| := lt_of_lt_of_le hi₁ (hmax i₁ (Finset.mem_univ i₁))
    have hle : ∀ k : V, |ξ k| ≤ |ξ i₀| := fun k ↦ hmax k (Finset.mem_univ k)
    have habs_r : |ξ r₀| = |ξ i₀| :=
      maxModulus_backward_reflTransGen hξ hle (hr₀_mem.reflTransGen i₀) rfl
    rw [hr₀_abs] at habs_r
    linarith
  exact ⟨hall_root, hall_le⟩

/-- **Theorem 3 (arbitrary normalized right zero-eigenvector)**: for a quasi-strongly connected
signed digraph satisfying `C1 ∨ C2`, if `ξ` is any right zero-eigenvector with `|ξ r| = 1` at some
rooted node, then `|ξ i| ≤ 1` for all `i`, node `i` is structurally balanced iff `|ξ i| = 1`, and
node `i` is structurally unbalanced iff `|ξ i| < 1`. -/
theorem theorem3_of_rightEigenvector {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) {ξ : V → ℝ} (hξ : G.laplacian *ᵥ ξ = 0)
    (hr_ex : ∃ r ∈ G.rootedSet, |ξ r| = 1) :
    (∀ i : V, |ξ i| ≤ 1) ∧
      (∀ i : V, G.IsStructurallyBalancedNode i ↔ |ξ i| = 1) ∧
      (∀ i : V, G.IsStructurallyUnbalancedNode i ↔ |ξ i| < 1) := by
  classical
  obtain ⟨hall_root, hall_le⟩ := abs_le_one_of_laplacian_mulVec_eq_zero hξ hr_ex
  have hbal_iff : ∀ i : V, G.IsStructurallyBalancedNode i ↔ |ξ i| = 1 := by
    intro i
    let S := G.closedAncestorNodes i
    have hNoExt : G.HasNoExternalInEdges S := G.hasNoExternalInEdges_closedAncestorNodes i
    have hL_ξ : (G.ancestorSubgraph i).laplacian *ᵥ (fun u : S ↦ ξ u.1) = 0 :=
      induce_laplacian_mulVec_of_hasNoExternalInEdges hNoExt hξ
    constructor
    · intro hbal
      obtain ⟨τ, hτ, hbal_τ⟩ :=
        (G.ancestorSubgraph i).isStructurallyBalanced_iff_exists_signVector.mp hbal
      have hLτ : (G.ancestorSubgraph i).laplacian *ᵥ τ = 0 :=
        laplacian_mulVec_signVector_eq_zero hτ hbal_τ
      obtain ⟨r, hr⟩ := hQSC
      have hr_mem : r ∈ S :=
        (G.mem_closedAncestorNodes_iff_reflTransGen i r).mpr (hr.reflTransGen i)
      have hsub_root : G.rootedSet ⊆ S := fun w hw ↦
        (G.mem_closedAncestorNodes_iff_reflTransGen i w).mpr (hw.reflTransGen i)
      let τ' : S → ℝ := if τ ⟨r, hr_mem⟩ = ξ r then τ else -τ
      have hτ' : IsSignVector τ' := by
        dsimp only [τ']
        split_ifs
        · exact hτ
        · exact isSignVector_neg hτ
      have hLτ' : (G.ancestorSubgraph i).laplacian *ᵥ τ' = 0 := by
        dsimp only [τ']; split_ifs
        · exact hLτ
        · rw [Matrix.mulVec_neg, hLτ, neg_zero]
      have hτ'_r : τ' ⟨r, hr_mem⟩ = ξ r := by
        dsimp only [τ']; split_ifs with heq
        · exact heq
        · rcases (abs_eq zero_le_one).mp (hall_root r hr) with h1 | h1 <;>
            rcases hτ ⟨r, hr_mem⟩ with ht | ht <;> simp_all
      let σr : G.rootedSet → ℝ := fun w ↦ ξ w.1
      let τr : G.rootedSet → ℝ := fun w ↦ τ' ⟨w.1, hsub_root w.2⟩
      have hσr : IsSignVector σr := fun w ↦ ((abs_eq zero_le_one).mp (hall_root w.1 w.2)).symm
      have hτr : IsSignVector τr := fun w ↦ hτ' ⟨w.1, hsub_root w.2⟩
      have hLr_ξ : (G.induce G.rootedSet).laplacian *ᵥ σr = 0 :=
        induce_laplacian_mulVec_of_hasNoExternalInEdges
          (fun _ hj _ hi hji ↦ hj (G.rootedSet_mem_of_hasEdge hi hji)) hξ
      have hbal_σr := (laplacian_mulVec_signVector_abs_eq hσr hLr_ξ).1
      have hbal_τr : ∀ a b : G.rootedSet,
          τr a * (G.induce G.rootedSet).adjWeight a b * τr b =
            |(G.induce G.rootedSet).adjWeight a b| := fun a b ↦ by
        have hτ'_bal := (laplacian_mulVec_signVector_abs_eq hτ' hLτ').1
        exact hτ'_bal ⟨a.1, hsub_root a.2⟩ ⟨b.1, hsub_root b.2⟩
      have hagree_r : ∀ w : G.rootedSet, τr w = σr w := by
        rcases (G.isStronglyConnected_induce_rootedSet).signVector_eq_or_eq_neg hσr hτr
            hbal_σr hbal_τr with hpos | hneg
        · exact hpos
        · exfalso
          have hr_neg := hneg ⟨r, hr⟩
          have hr_eq : τr ⟨r, hr⟩ = σr ⟨r, hr⟩ := hτ'_r
          have hr_ne : σr ⟨r, hr⟩ ≠ 0 := hσr.ne_zero ⟨r, hr⟩
          exact hr_ne (by linarith)
      let δ : S → ℝ := fun u ↦ ξ u.1 - τ' u
      have hLδ : (G.ancestorSubgraph i).laplacian *ᵥ δ = 0 := by
        have hsub : δ = (fun u : S ↦ ξ u.1) - τ' := rfl
        rw [hsub, Matrix.mulVec_sub, hL_ξ, hLτ', sub_zero]
      have hδ_zero : ∀ u : S, δ u = 0 := by
        have : Nonempty S := ⟨⟨i, G.self_mem_closedAncestorNodes i⟩⟩
        obtain ⟨u₀, -, hmax⟩ :=
          Finset.exists_max_image Finset.univ (fun u : S ↦ |δ u|) Finset.univ_nonempty
        have hM0 : |δ u₀| = 0 := by
          have hrel_S : Relation.ReflTransGen (G.ancestorSubgraph i).HasEdge
              ⟨r, hr_mem⟩ u₀ := by
            have hrel_G := hr.reflTransGen u₀.1
            clear hmax
            have lift : ∀ {x y : V}, Relation.ReflTransGen G.HasEdge x y →
                ∀ (hy : y ∈ S), ∃ (hx : x ∈ S),
                  Relation.ReflTransGen (G.ancestorSubgraph i).HasEdge ⟨x, hx⟩ ⟨y, hy⟩ := by
              intro x y hxy; induction hxy with
              | refl => exact fun hy ↦ ⟨hy, Relation.ReflTransGen.refl⟩
              | tail _ hbc ih =>
                intro hy
                have hmem : _ ∈ S := G.closedAncestorNodes_mem_of_hasEdge hy hbc
                obtain ⟨hx, hp⟩ := ih hmem
                exact ⟨hx, hp.tail hbc⟩
            obtain ⟨_, hp⟩ := lift hrel_G u₀.2
            exact hp
          have hδr : δ ⟨r, hr_mem⟩ = 0 := sub_eq_zero.mpr (hagree_r ⟨r, hr⟩).symm
          have habs_r : |δ ⟨r, hr_mem⟩| = |δ u₀| :=
            maxModulus_backward_reflTransGen hLδ (fun k ↦ hmax k (Finset.mem_univ k)) hrel_S rfl
          simpa [hδr] using habs_r.symm
        intro u
        have hle0 : |δ u| ≤ 0 := hM0 ▸ hmax u (Finset.mem_univ u)
        exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
      have hi_eq : ξ i = τ' ⟨i, G.self_mem_closedAncestorNodes i⟩ :=
        sub_eq_zero.mp (hδ_zero ⟨i, G.self_mem_closedAncestorNodes i⟩)
      rw [hi_eq, hτ'.abs_eq_one]
    · intro hi1
      have hS_abs : ∀ u : S, |ξ u.1| = 1 := fun u ↦ by
        have hrel_G : Relation.ReflTransGen G.HasEdge u.1 i :=
          (G.mem_closedAncestorNodes_iff_reflTransGen i u.1).mp u.2
        exact maxModulus_backward_reflTransGen hξ hall_le hrel_G hi1
      let σS : S → ℝ := fun u ↦ ξ u.1
      have hσS : IsSignVector σS := fun u ↦ ((abs_eq zero_le_one).mp (hS_abs u)).symm
      exact (laplacian_mulVec_signVector_abs_eq hσS hL_ξ).2
  have hunbal_iff : ∀ i : V, G.IsStructurallyUnbalancedNode i ↔ |ξ i| < 1 := by
    intro i
    rw [isStructurallyUnbalancedNode_iff, hbal_iff i]
    exact ⟨fun hne ↦ lt_of_le_of_ne (hall_le i) hne, fun hlt ↦ hlt.ne⟩
  exact ⟨hall_le, hbal_iff, hunbal_iff⟩

/-- **Theorem 3 (explicit Theorem 1 eigenvector version)**: under a standard rooted split with
balancing sign vector `σ`, `ξ = G.splitRightEigenvector m hm σ` satisfies `|ξ i| ≤ 1`,
`G.IsStructurallyBalancedNode i ↔ |ξ i| = 1`, and
`G.IsStructurallyUnbalancedNode i ↔ |ξ i| < 1`. -/
theorem theorem3_splitRightEigenvector {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm)
    {σ : Fin m → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * (G.rootedSubgraph m hm).adjWeight i j * σ j =
      |(G.rootedSubgraph m hm).adjWeight i j|) :
    let ξ := G.splitRightEigenvector m hm σ
    (∀ i : Fin n, |ξ i| ≤ 1) ∧
      (∀ i : Fin n, G.IsStructurallyBalancedNode i ↔ |ξ i| = 1) ∧
      (∀ i : Fin n, G.IsStructurallyUnbalancedNode i ↔ |ξ i| < 1) := by
  dsimp only
  obtain ⟨_, _, _, hLξ, _, _⟩ := theorem1_splitRightEigenvector hQSC hsplit hσ hbal
  have h1_le_m : 1 ≤ m := one_le_of_isQuasiStronglyConnected_of_isStandardRootedSplit hQSC hsplit
  let r₀ : Fin m := ⟨0, h1_le_m⟩
  let r : Fin n := finSplitEquiv m hm (Sum.inl r₀)
  refine theorem3_of_rightEigenvector hQSC hLξ ⟨r, (hsplit r).mpr r₀.2, ?_⟩
  rw [show r = finSplitEquiv m hm (Sum.inl r₀) from rfl, splitRightEigenvector_inl]
  exact hσ.abs_eq_one r₀

/-- Coordinate-free spectral pair `(ξ, η)` for any quasi-strongly connected signed digraph
satisfying `C1 ∨ C2`: `L *ᵥ ξ = 0`, `η ᵥ* L = 0`, `0 < η ⬝ᵥ ξ`, `η` vanishes on non-rooted nodes,
`rankOneSpectralProjector ξ η` is the zero-spectral projector of `G.laplacian`, `ξ` spans the
right kernel of `L`, and `ξ` satisfies Theorem 3 (`|ξ i| = 1 ↔ IsStructurallyBalancedNode i`). -/
theorem IsQuasiStronglyConnected.exists_spectral_pair {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) (hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2) :
    ∃ (ξ η : V → ℝ),
      G.laplacian *ᵥ ξ = 0 ∧
      η ᵥ* G.laplacian = 0 ∧
      0 < η ⬝ᵥ ξ ∧
      (∀ r ∈ G.rootedSet, |ξ r| = 1) ∧
      (∀ i, |ξ i| ≤ 1) ∧
      (∀ j ∈ G.nonRootedSet, η j = 0) ∧
      (∀ v : V → ℝ, G.laplacian *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • ξ) ∧
      IsZeroSpectralProjector G.laplacian (rankOneSpectralProjector ξ η) ∧
      (∀ i, G.IsStructurallyBalancedNode i ↔ |ξ i| = 1) ∧
      (∀ i, G.IsStructurallyUnbalancedNode i ↔ |ξ i| < 1) := by
  obtain ⟨m, hm, e, hsplit⟩ := exists_reindex_isStandardRootedSplit G
  let G' := G.reindex e
  have hQSC' : G'.IsQuasiStronglyConnected := (G.isQuasiStronglyConnected_reindex_iff e).mpr hQSC
  have hC12' : G'.SatisfiesC1 ∨ G'.SatisfiesC2 := by
    rw [satisfiesC1_or_satisfiesC2_iff_induce_rootedSet] at hC12 ⊢
    let eR : G'.rootedSet ≃ G.rootedSet :=
      { toFun := fun x ↦ ⟨e x.1, (G.isRootedNode_reindex_iff e x.1).mp x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rw [mem_rootedSet_iff, G.isRootedNode_reindex_iff e (e.symm y.1)]
          simp only [Equiv.apply_symm_apply]
          exact y.2⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
    have hre : G'.induce G'.rootedSet = (G.induce G.rootedSet).reindex eR := by ext a b; rfl
    rwa [hre, isStructurallyBalanced_reindex_iff]
  have hbal' : (G'.rootedSubgraph m hm).IsStructurallyBalanced :=
    (satisfiesC1_or_satisfiesC2_iff_isStructurallyBalanced_rootedSubgraph hsplit).mp hC12'
  obtain ⟨σ, hσ, hbal_σ⟩ :=
    (G'.rootedSubgraph m hm).isStructurallyBalanced_iff_exists_signVector.mp hbal'
  let ξ' : Fin (Fintype.card V) → ℝ := G'.splitRightEigenvector m hm σ
  let η' : Fin (Fintype.card V) → ℝ := G'.splitLeftEigenvector m hm σ
  obtain ⟨_, _, _, hLξ', hker', _⟩ := theorem1_splitRightEigenvector hQSC' hsplit hσ hbal_σ
  obtain ⟨hηL', hdot', hP'⟩ := isZeroSpectralProjector_split hQSC' hsplit hσ hbal_σ
  let ξ : V → ℝ := ξ' ∘ e.symm
  let η : V → ℝ := η' ∘ e.symm
  have hξ_comp : ξ ∘ e = ξ' := by ext k; simp [ξ]
  have hη_comp : η ∘ e = η' := by ext k; simp [η]
  have hLξ : G.laplacian *ᵥ ξ = 0 := by
    ext i
    have hi : (G'.laplacian *ᵥ ξ') (e.symm i) = 0 := congrFun hLξ' (e.symm i)
    rw [G.laplacian_reindex e, ← hξ_comp, submatrix_mulVec_equiv] at hi
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using hi
  have hηL : η ᵥ* G.laplacian = 0 := by
    ext i
    have hi : (η' ᵥ* G'.laplacian) (e.symm i) = 0 := congrFun hηL' (e.symm i)
    rw [G.laplacian_reindex e, ← hη_comp, vecMul_submatrix_equiv] at hi
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using hi
  have hdot : 0 < η ⬝ᵥ ξ := by
    rw [← dotProduct_comp_equiv e η ξ, hη_comp, hξ_comp]
    exact hdot'
  have h1_le_m : 1 ≤ m := one_le_of_isQuasiStronglyConnected_of_isStandardRootedSplit hQSC' hsplit
  let r₀ : Fin m := ⟨0, h1_le_m⟩
  let r' : Fin (Fintype.card V) := finSplitEquiv m hm (Sum.inl r₀)
  have hr_root : e r' ∈ G.rootedSet := by
    rw [mem_rootedSet_iff, ← G.isRootedNode_reindex_iff e r']
    exact (hsplit r').mpr r₀.2
  have hr_abs : |ξ (e r')| = 1 := by
    simp only [ξ, Function.comp_apply, Equiv.symm_apply_apply]
    change |G'.splitRightEigenvector m hm σ (finSplitEquiv m hm (Sum.inl r₀))| = 1
    rw [G'.splitRightEigenvector_inl m hm σ r₀, hσ.abs_eq_one r₀]
  obtain ⟨hall_root, _⟩ := abs_le_one_of_laplacian_mulVec_eq_zero hLξ ⟨e r', hr_root, hr_abs⟩
  obtain ⟨hall_le, hbal_node, hunbal_node⟩ :=
    theorem3_of_rightEigenvector hQSC hLξ ⟨e r', hr_root, hr_abs⟩
  have hη_nr : ∀ j ∈ G.nonRootedSet, η j = 0 := by
    intro j hj
    have hj' : ¬ G'.IsRootedNode (e.symm j) := by
      rw [G.isRootedNode_reindex_iff e (e.symm j), Equiv.apply_symm_apply]
      exact hj
    have hge : ¬ (e.symm j).1 < m := fun hlt ↦ hj' ((hsplit _).mpr hlt)
    let jnr : Fin (Fintype.card V - m) := ⟨(e.symm j).1 - m, by omega⟩
    have heq_nr : finSplitEquiv m hm (Sum.inr jnr) = e.symm j := by
      ext; simp [jnr]; omega
    simp only [η, Function.comp_apply, ← heq_nr]
    exact G'.splitLeftEigenvector_inr m hm σ jnr
  have hker : ∀ v : V → ℝ, G.laplacian *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • ξ := by
    intro v
    have hv_equiv : G.laplacian *ᵥ v = 0 ↔ G'.laplacian *ᵥ (v ∘ e) = 0 := by
      rw [G.laplacian_reindex e, submatrix_mulVec_equiv]
      exact ⟨fun h ↦ by ext k; exact congrFun h (e k),
        fun h ↦ by ext i; simpa using congrFun h (e.symm i)⟩
    rw [hv_equiv, hker' (v ∘ e)]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, funext fun i ↦ ?_⟩
      simpa [ξ, ξ', Function.comp_apply] using congrFun hc (e.symm i)
    · rintro ⟨c, rfl⟩
      refine ⟨c, funext fun k ↦ ?_⟩
      simp [ξ, ξ', Function.comp_apply]
  have hP : IsZeroSpectralProjector G.laplacian (rankOneSpectralProjector ξ η) := by
    have hPsub :
        (rankOneSpectralProjector ξ η).submatrix e e = rankOneSpectralProjector ξ' η' := by
      ext i j
      simp only [Matrix.submatrix_apply, rankOneSpectralProjector_apply, ξ, η,
        Function.comp_apply, Equiv.symm_apply_apply]
      rw [← dotProduct_comp_equiv e η ξ, hη_comp, hξ_comp]
    rw [← isZeroSpectralProjector_submatrix_equiv e, hPsub, ← G.laplacian_reindex e]
    exact hP'
  exact ⟨ξ, η, hLξ, hηL, hdot, hall_root, hall_le, hη_nr, hker, hP, hbal_node, hunbal_node⟩

end Theorem3AndLemma2

/-- **Repaired Lemma 2 (structural balance part)**: a quasi-strongly connected signed digraph is
structurally balanced if and only if every node is a structurally balanced node. -/
theorem IsQuasiStronglyConnected.isStructurallyBalanced_iff_forall_isStructurallyBalancedNode
    {V : Type*} [Finite V] {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    G.IsStructurallyBalanced ↔ ∀ i : V, G.IsStructurallyBalancedNode i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hbal i ↦ hbal.isStructurallyBalancedNode i, fun hall ↦ ?_⟩
  have ⟨r, _⟩ := hQSC
  have hsub : G.rootedSet ⊆ G.closedAncestorNodes r := fun w hw ↦
    (G.mem_closedAncestorNodes_iff_reflTransGen r w).mpr (hw.reflTransGen r)
  have hbal_r : (G.ancestorSubgraph r).IsStructurallyBalanced := hall r
  have hbal_root : (G.induce G.rootedSet).IsStructurallyBalanced := by
    have heq : G.induce G.rootedSet =
        ((G.ancestorSubgraph r).induce {u | u.1 ∈ G.rootedSet}).reindex
          ⟨fun u ↦ ⟨⟨u.1, hsub u.2⟩, u.2⟩, fun u ↦ ⟨u.1.1, u.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ := by ext a b; rfl
    rw [heq, isStructurallyBalanced_reindex_iff]
    exact hbal_r.induce _
  have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
    (satisfiesC1_or_satisfiesC2_iff_induce_rootedSet G).mpr hbal_root
  obtain ⟨ξ, _, hLξ, _, _, _, _, _, _, _, hbal_node, _⟩ :=
    IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
  have hξ_sign : IsSignVector ξ := fun i ↦
    ((abs_eq zero_le_one).mp ((hbal_node i).mp (hall i))).symm
  exact (laplacian_mulVec_signVector_abs_eq hξ_sign hLξ).2

/-- **Repaired Lemma 2 (structural unbalance part)**: a quasi-strongly connected signed digraph is
structurally unbalanced if and only if at least one node is a structurally unbalanced node. -/
theorem IsQuasiStronglyConnected.isStructurallyUnbalanced_iff_exists_isStructurallyUnbalancedNode
    {V : Type*} [Finite V] {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    G.IsStructurallyUnbalanced ↔ ∃ i : V, G.IsStructurallyUnbalancedNode i := by
  rw [isStructurallyUnbalanced_iff,
    hQSC.isStructurallyBalanced_iff_forall_isStructurallyBalancedNode]
  push Not
  rfl

end SignedDigraph

end Papers.arxiv_2105_02402
