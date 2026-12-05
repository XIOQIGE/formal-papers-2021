module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar T K, Chithra A V (Chithra A),
   "Normalized Laplacian spectra of central vertex join and central edge join of graphs",
   arXiv:2105.05368 (v1), https://arxiv.org/abs/2105.05368. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Coronal, Block Determinants, and Normalized Laplacian Preliminaries

This module formalizes the spectral-graph and block-matrix preliminaries of Jahfar T K and
Chithra A V, *"Normalized Laplacian spectra of central vertex join and central edge join of
graphs"* (`arXiv:2105.05368v1`) under standard Lean axioms.

Specifically, we establish:
1. **Ordered normalized Laplacian eigenvalues and $\mathcal{L}$-cospectrality**: nondecreasing
   eigenvalue enumeration `normLapEigenvalues`, spectral enclosure in `[0, 2]`, vanishing of the
   smallest eigenvalue on every nonempty graph, strict positivity of higher eigenvalues on
   connected graphs, the exact affine relation with `SimpleGraph.adjEigenvalues` on regular graphs
   of positive degree, and preservation of vertex count, regularity degree, and edge count under
   $\mathcal{L}$-cospectrality of regular graphs.
2. **Degree Kirchhoff index and Kemeny's constant**: resistance-sum definition
   `degreeKirchhoffIndex`, ordered-pair sum representation on `Fin n`, spectral reciprocal-sum
   identity for `SimpleGraph.kemenyConstant`, and the Chen–Zhang identity relating the degree
   Kirchhoff index to normalized Laplacian eigenvalues on connected graphs.
3. **Block determinants, Hoffman's polynomial, and regular-graph determinant factorizations**:
   invertible-corner Schur-complement determinant formulas, single-commutator block determinant
   reduction, Hoffman's polynomial `hoffmanPolynomial` on connected regular graphs, polynomial
   uniqueness from an unbounded ray, and universal determinant factorizations for
   `a • 1 + b • A(G) + c • J` and `a • 1 + b • ℒ(G) + c • J` on arbitrary regular graphs.
4. **Matrix coronal, generalized coronal, and rank-one updates**: `allOnesVec`, `allOnesMatrix`,
   `matrixCoronal`, `genMatrixCoronal`, closed-form coronal formulas for constant-row-sum matrices,
   regular adjacency matrices, combinatorial Laplacians, and Hadamard-perturbed normalized
   Laplacians, rank-one determinant and characteristic-matrix updates, and the explicit inverse of
   `c • 1 - d • J`.

## Main declarations

- **All-ones vector and matrix**: `allOnesVec`, `allOnesMatrix`.
- **Normalized Laplacian spectrum and cospectrality**: `normLapEigenvalues`,
  `normLapEigenvalues_monotone`, `normLapEigenvalues_zero`,
  `normLapEigenvalues_pos_of_connected`, `normLapMatrix_of_isRegularOfDegree`,
  `normLapEigenvalues_of_isRegularOfDegree`, `AreNormLapCospectral`,
  `AreNormLapCospectral.deg_eq_of_isRegularOfDegree`,
  `AreNormLapCospectral.card_edgeFinset_eq_of_isRegularOfDegree`.
- **Degree Kirchhoff index and Kemeny's constant**: `degreeKirchhoffIndex`,
  `degreeKirchhoffIndex_eq_sum_lt`, `kemenyConstant_eq_sum_inv_normLapEigenvalues`,
  `degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant`,
  `degreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv`.
- **Block determinants, Hoffman polynomial, and universal regular-graph determinants**:
  `det_fromBlocks_of_isUnit_left`, `det_fromBlocks_of_isUnit_right`, `det_fromBlocks_of_commute`,
  `hoffmanPolynomial`, `aeval_hoffmanPolynomial`, `eval_hoffmanPolynomial_self`,
  `eval_hoffmanPolynomial_of_mem_roots_of_ne`, `eq_of_forall_gt_eval_eq`,
  `det_smul_one_add_smul_adjMatrix_add_smul_allOnes`,
  `det_smul_one_add_smul_normLapMatrix_add_smul_allOnes`.
- **Matrix coronal and rank-one updates**: `matrixCoronal`, `genMatrixCoronal`,
  `genMatrixCoronal_one`, `genMatrixCoronal_normLapMatrix`, `matrixCoronal_adjMatrix`,
  `matrixCoronal_lapMatrix`, `matrixCoronal_smul_lapMatrix`, `det_add_smul_allOnesMatrix`,
  `det_charmatrix_sub_smul_allOnesMatrix`, `isUnit_smul_one_sub_smul_allOnesMatrix`,
  `inv_smul_one_sub_smul_allOnesMatrix`.

## Source correspondence

Corresponds to Sections 1–2 (and the cospectrality step of Section 5) of `arXiv:2105.05368v1`
(`normalisedcentralfinal.tex`):
- **Section 1, lines 94–101**: `normLapEigenvalues`, `normLapEigenvalues_monotone`,
  `normLapEigenvalues_nonneg`, `normLapEigenvalues_le_two`, `roots_charpoly_normLapMatrix`,
  `charpoly_normLapMatrix_eq_prod`, `normLapEigenvalues_zero`,
  `normLapEigenvalues_pos_of_connected`, `normLapMatrix_of_isRegularOfDegree`,
  `normLapEigenvalues_of_isRegularOfDegree`, `AreNormLapCospectral`.
- **Section 1, lines 101–107**: `degreeKirchhoffIndex`, `degreeKirchhoffIndex_eq_sum_degree`,
  `degreeKirchhoffIndex_eq_sum_lt`, `kemenyConstant_eq_sum_inv_normLapEigenvalues`,
  `degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant`,
  `degreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv`.
- **Section 2, Lemma 2.1 (lines 118–124)**: `det_fromBlocks_of_isUnit_left`,
  `det_fromBlocks_of_isUnit_right`, `det_fromBlocks_of_commute`.
- **Section 2, Lemma 2.2 (lines 131–133)**: `hoffmanPolynomial`, `aeval_hoffmanPolynomial`,
  `eval_hoffmanPolynomial_self`, `eval_hoffmanPolynomial_of_mem_roots_of_ne`,
  `eval_hoffmanPolynomial_adjEigenvalues_of_ne_zero`.
- **Section 2, Definition 2.1 (lines 135–140)**: `allOnesVec`, `allOnesMatrix`, `matrixCoronal`,
  `genMatrixCoronal`, `genMatrixCoronal_one`, `genMatrixCoronal_normLapMatrix`.
- **Section 2, Lemma 2.3 & Laplacian coronal remark (lines 142–146)**: `matrixCoronal_adjMatrix`,
  `matrixCoronal_lapMatrix`, `matrixCoronal_smul_lapMatrix`.
- **Section 2, Lemma 2.4 & Corollary 2.5 (lines 150–155)**: `det_add_smul_allOnesMatrix`,
  `det_charmatrix_sub_smul_allOnesMatrix`.
- **Section 2, Lemma 2.6 (lines 156–158)**: `isUnit_smul_one_sub_smul_allOnesMatrix`,
  `inv_smul_one_sub_smul_allOnesMatrix`.
- **Section 5, Theorem 5.1 regularity step (line 500)**:
  `AreNormLapCospectral.card_eq`, `AreNormLapCospectral.deg_eq_of_isRegularOfDegree`,
  `AreNormLapCospectral.card_edgeFinset_eq_of_isRegularOfDegree`.

-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_05368

/-! ### 1. All-Ones Vector and All-Ones Matrix -/

section AllOnes

/-- The all-ones real vector indexed by `n`. -/
def allOnesVec (n : Type*) : n → ℝ := fun _ ↦ 1

/-- Definitional expansion of `allOnesVec`. -/
theorem allOnesVec_def (n : Type*) : allOnesVec n = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesVec_apply {n : Type*} (i : n) : allOnesVec n i = 1 := rfl

@[simp, grind =]
theorem dotProduct_allOnesVec_self (n : Type*) [Fintype n] :
    allOnesVec n ⬝ᵥ allOnesVec n = (Fintype.card n : ℝ) := by
  simp [dotProduct]

/-- The square `n × n` real matrix whose entries are all `1`. -/
def allOnesMatrix (n : Type*) : Matrix n n ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesMatrix`. -/
theorem allOnesMatrix_def (n : Type*) : allOnesMatrix n = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesMatrix_apply {n : Type*} (i j : n) : allOnesMatrix n i j = 1 := rfl

/-- Outer-product representation `J_n = 1 ⊗ 1` of `allOnesMatrix`. -/
theorem allOnesMatrix_eq_vecMulVec (n : Type*) :
    allOnesMatrix n = Matrix.vecMulVec (allOnesVec n) (allOnesVec n) := by
  ext i j; simp [Matrix.vecMulVec_apply]

@[simp]
theorem transpose_allOnesMatrix (n : Type*) : (allOnesMatrix n)ᵀ = allOnesMatrix n := by
  ext i j; rfl

/-- The all-ones matrix is symmetric. -/
theorem isSymm_allOnesMatrix (n : Type*) : (allOnesMatrix n).IsSymm := transpose_allOnesMatrix n

@[simp]
theorem allOnesMatrix_mulVec {n : Type*} [Fintype n] (v : n → ℝ) :
    allOnesMatrix n *ᵥ v = (allOnesVec n ⬝ᵥ v) • allOnesVec n := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Multiplying `allOnesMatrix n` by `allOnesVec n` scales `allOnesVec n` by `Fintype.card n`. -/
theorem allOnesMatrix_mulVec_allOnesVec (n : Type*) [Fintype n] :
    allOnesMatrix n *ᵥ allOnesVec n = (Fintype.card n : ℝ) • allOnesVec n := by
  rw [allOnesMatrix_mulVec, dotProduct_allOnesVec_self]

@[simp]
theorem allOnesMatrix_mul_allOnesMatrix (n : Type*) [Fintype n] :
    allOnesMatrix n * allOnesMatrix n = (Fintype.card n : ℝ) • allOnesMatrix n := by
  ext i j; simp [Matrix.mul_apply]

end AllOnes

/-! ### 2. Ordered Normalized Laplacian Eigenvalues and $\mathcal{L}$-Cospectrality -/

section NormLapSpectrum

private lemma eq_of_monotone_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  have hcount : ∀ {u v : Fin n → ℝ}, Monotone u → Monotone v →
      Multiset.map u Finset.univ.val = Multiset.map v Finset.univ.val →
      ∀ i : Fin n, ¬ u i < v i := by
    intro u v hu hv huv i hlt
    let t := u i
    have hc_eq : (Finset.univ.filter (fun k : Fin n ↦ u k ≤ t)).card =
        (Finset.univ.filter (fun k : Fin n ↦ v k ≤ t)).card := by
      have hm_filt := congrArg (fun m : Multiset ℝ ↦ (m.filter (· ≤ t)).card) huv
      simpa only [Multiset.filter_map, Multiset.card_map, Finset.card_def,
        Finset.filter_val, Function.comp_def] using hm_filt
    have hlow : i.val + 1 ≤ (Finset.univ.filter (fun k : Fin n ↦ u k ≤ t)).card := by
      have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun k : Fin n ↦ u k ≤ t) := fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hu (Finset.mem_Iic.mp hk)⟩
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    have hhigh : (Finset.univ.filter (fun k : Fin n ↦ v k ≤ t)).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun k : Fin n ↦ v k ≤ t) ⊆ Finset.Iio i := fun k hk ↦ by
        rw [Finset.mem_Iio]; by_contra hge
        linarith [(Finset.mem_filter.mp hk).2, hv (not_lt.mp hge)]
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    omega
  funext i
  exact le_antisymm (not_lt.mp (hcount hg hf hm.symm i)) (not_lt.mp (hcount hf hg hm i))

private lemma roots_multiset_prod_X_sub_C (s : Multiset ℝ) :
    (Multiset.map (fun a : ℝ ↦ Polynomial.X - Polynomial.C a) s).prod.roots = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hne : (Multiset.map (fun b : ℝ ↦ Polynomial.X - Polynomial.C b) s).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h0
      exact Polynomial.X_sub_C_ne_zero b hb
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hne),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private lemma eq_bot_of_isRegularOfDegree_zero {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 0) : G = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hpos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  simp [hG.degree_eq u] at hpos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The normalized Laplacian eigenvalues of a finite simple graph `G`, indexed in nondecreasing
order `0 = μ̃₁(G) ≤ μ̃₂(G) ≤ … ≤ μ̃ₙ(G)` on `Fin (Fintype.card V)` by reversing
`Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def normLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  G.isHermitian_normLapMatrix.eigenvalues₀ ∘ Fin.rev

/-- Definitional expansion of `normLapEigenvalues`. -/
theorem normLapEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    normLapEigenvalues G = G.isHermitian_normLapMatrix.eigenvalues₀ ∘ Fin.rev := rfl

@[simp, grind =]
theorem normLapEigenvalues_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    normLapEigenvalues G i = G.isHermitian_normLapMatrix.eigenvalues₀ i.rev := rfl

/-- The tuple `normLapEigenvalues G` is nondecreasing. -/
theorem normLapEigenvalues_monotone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (normLapEigenvalues G) :=
  fun _ _ hij ↦ G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvalues_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : 0 ≤ normLapEigenvalues G i :=
  G.eigenvalues₀_normLapMatrix_nonneg i.rev

/-- Every normalized Laplacian eigenvalue is at most `2`. -/
theorem normLapEigenvalues_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : normLapEigenvalues G i ≤ 2 :=
  G.eigenvalues₀_normLapMatrix_le_two i.rev

/-- The multiset of roots of `G.normLapMatrix.charpoly` equals the multiset of entries of
`normLapEigenvalues G`. -/
theorem roots_charpoly_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapMatrix.charpoly.roots = Multiset.map (normLapEigenvalues G) Finset.univ.val := by
  have hrev : Multiset.map Fin.rev (Finset.univ : Finset (Fin (Fintype.card V))).val =
      (Finset.univ : Finset (Fin (Fintype.card V))).val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  have h0 := G.isHermitian_normLapMatrix.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h0
  rw [h0, normLapEigenvalues_def, ← Multiset.map_map, hrev]

/-- Linear factorization of `G.normLapMatrix.charpoly` into its ordered normalized Laplacian
eigenvalues. -/
theorem charpoly_normLapMatrix_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapMatrix.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (normLapEigenvalues G i)) := by
  rw [G.isHermitian_normLapMatrix.charpoly_eq]
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm.trans Fin.revPerm
  refine Fintype.prod_equiv e _ _ fun v ↦ ?_
  simp [e, Matrix.IsHermitian.eigenvalues]

/-- Every normalized Laplacian eigenvalue is a root of `G.normLapMatrix.charpoly`. -/
@[grind =]
theorem eval_charpoly_normLapMatrix_normLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.normLapMatrix.charpoly.eval (normLapEigenvalues G i) = 0 := by
  rw [charpoly_normLapMatrix_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The sum of `normLapEigenvalues G` equals `G.normLapMatrix.trace`. -/
theorem sum_normLapEigenvalues_eq_trace (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), normLapEigenvalues G i = G.normLapMatrix.trace := by
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm.trans Fin.revPerm
  have hsum : ∑ i : Fin (Fintype.card V), normLapEigenvalues G i =
      ∑ v : V, G.isHermitian_normLapMatrix.eigenvalues v :=
    (Fintype.sum_equiv e _ _ fun v ↦ by simp [e, Matrix.IsHermitian.eigenvalues]).symm
  rw [hsum]
  simpa using G.isHermitian_normLapMatrix.trace_eq_sum_eigenvalues.symm

/-- The product of `normLapEigenvalues G` equals `G.normLapMatrix.det`. -/
theorem prod_normLapEigenvalues_eq_det (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∏ i : Fin (Fintype.card V), normLapEigenvalues G i = G.normLapMatrix.det := by
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm.trans Fin.revPerm
  have hprod : ∏ i : Fin (Fintype.card V), normLapEigenvalues G i =
      ∏ v : V, G.isHermitian_normLapMatrix.eigenvalues v :=
    (Fintype.prod_equiv e _ _ fun v ↦ by simp [e, Matrix.IsHermitian.eigenvalues]).symm
  rw [hprod]
  simpa using G.isHermitian_normLapMatrix.det_eq_prod_eigenvalues.symm

/-- For every nonempty finite simple graph `G`, the smallest normalized Laplacian eigenvalue
`normLapEigenvalues G ⟨0, h⟩` equals `0`. -/
theorem normLapEigenvalues_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 0 < Fintype.card V) :
    normLapEigenvalues G ⟨0, h⟩ = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp h
  have hker : ∃ v : V → ℝ, v ≠ 0 ∧ G.normLapMatrix *ᵥ v = 0 := by
    by_cases hall : ∀ u : V, G.degree u = 0
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      refine ⟨Pi.single u₀ 1, fun hz ↦ ?_, ?_⟩
      · have h1 := congrFun hz u₀; simp at h1
      · have hzero : G.normLapMatrix = 0 := by
          ext u w
          by_cases huw : u = w
          · subst huw; simp [hall]
          · have hnadj : ¬ G.Adj u w := fun hadj ↦ by
              have hpos : 0 < G.degree u := by
                rw [← G.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
              exact absurd (hall u) hpos.ne'
            simp [huw, hnadj]
        rw [hzero, Matrix.zero_mulVec]
    · push Not at hall
      obtain ⟨u₀, hu₀⟩ := hall
      refine ⟨fun u ↦ Real.sqrt (G.degree u), fun hz ↦ ?_, G.normLapMatrix_mulVec_sqrtDeg_eq_zero⟩
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu₀))).ne' (congrFun hz u₀)
  have hdet : G.normLapMatrix.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨hker.choose, hker.choose_spec.1, hker.choose_spec.2⟩
  rw [← prod_normLapEigenvalues_eq_det G, Finset.prod_eq_zero_iff] at hdet
  obtain ⟨j, -, hj⟩ := hdet
  exact le_antisymm
    ((normLapEigenvalues_monotone G (Fin.zero_le j)).trans_eq hj)
    (normLapEigenvalues_nonneg G ⟨0, h⟩)

omit [DecidableEq V] in
private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- On a connected finite simple graph `G`, every normalized Laplacian eigenvalue after index `0`
is strictly positive (`0 = μ̃₁(G) < μ̃₂(G) ≤ … ≤ μ̃ₙ(G)`). -/
theorem normLapEigenvalues_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i : Fin (Fintype.card V)) (hi : i.val ≠ 0) :
    0 < normLapEigenvalues G i := by
  by_cases hnt : Nontrivial V
  · refine lt_of_le_of_ne (normLapEigenvalues_nonneg G i) fun hzero ↦ ?_
    obtain ⟨u₀⟩ := hG.nonempty
    let dsqrt : V → ℝ := fun u ↦ Real.sqrt (G.degree u)
    have hker_le : LinearMap.ker G.normLapMatrix.mulVecLin ≤ Submodule.span ℝ {dsqrt} := by
      intro y hy
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, G.normLapMatrix_mulVec_eq_zero_iff] at hy
      have hwalk : ∀ u : V, y u / dsqrt u = y u₀ / dsqrt u₀ := fun u ↦ by
        obtain ⟨p⟩ := hG.preconnected u₀ u
        induction p with
        | nil => rfl
        | @cons a b _ hadj _ ih => exact ih.trans (hy a b hadj).symm
      rw [Submodule.mem_span_singleton]
      refine ⟨y u₀ / dsqrt u₀, funext fun u ↦ ?_⟩
      have hdu : dsqrt u ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG u))).ne'
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (eq_div_iff hdu).mp (hwalk u).symm
    have hfin_ker : Module.finrank ℝ (LinearMap.ker G.normLapMatrix.mulVecLin) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.ker G.normLapMatrix.mulVecLin)
          ≤ Module.finrank ℝ (Submodule.span ℝ ({dsqrt} : Set (V → ℝ))) :=
            Submodule.finrank_mono hker_le
        _ ≤ ({dsqrt} : Set (V → ℝ)).toFinset.card := finrank_span_le_card {dsqrt}
        _ = 1 := by simp
    have hrn := LinearMap.finrank_range_add_finrank_ker G.normLapMatrix.mulVecLin
    rw [Module.finrank_pi] at hrn
    have hrank_ge : Fintype.card V - 1 ≤ G.normLapMatrix.rank := by
      change Fintype.card V - 1 ≤ Module.finrank ℝ (LinearMap.range G.normLapMatrix.mulVecLin)
      omega
    have hcard_ge : 2 ≤ Fintype.card V := Fintype.one_lt_card
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have hne_rev : i₀.rev ≠ i.rev := fun h ↦ hi (congrArg Fin.val (Fin.rev_injective h)).symm
    have hz₀ : G.isHermitian_normLapMatrix.eigenvalues₀ i₀.rev = 0 :=
      normLapEigenvalues_zero G (by omega)
    have hzi : G.isHermitian_normLapMatrix.eigenvalues₀ i.rev = 0 := hzero.symm
    have hrank_eq := G.isHermitian_normLapMatrix.rank_eq_card_non_zero_eigenvalues₀
    rw [Fintype.card_subtype] at hrank_eq
    have hsub : Finset.univ.filter
        (fun j : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ j ≠ 0) ⊆
        (Finset.univ.erase i₀.rev).erase i.rev := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun h ↦ hj' (h ▸ hzi),
        Finset.mem_erase.mpr ⟨fun h ↦ hj' (h ▸ hz₀), Finset.mem_univ j⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_rev.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hcard_le
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnt
    omega

/-- For an `r`-regular graph `G` of positive degree `0 < r`, the normalized Laplacian satisfies
`G.normLapMatrix = 1 - (r : ℝ)⁻¹ • G.adjMatrix ℝ`. -/
theorem normLapMatrix_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 0 < r) :
    G.normLapMatrix = 1 - (r : ℝ)⁻¹ • G.adjMatrix ℝ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [G.normLapMatrix_apply_self_of_degree_pos (by rw [hG.degree_eq u]; exact hr)]
    simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj hadj, hG.degree_eq u, hG.degree_eq v,
        Real.sqrt_mul_self hr_pos.le]
      simp [huv, Matrix.one_apply_ne, SimpleGraph.adjMatrix_apply, hadj]
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
      simp [huv, Matrix.one_apply_ne, SimpleGraph.adjMatrix_apply, hadj]

/-- For an `r`-regular graph `G` of positive degree `0 < r`, the ordered normalized Laplacian and
adjacency eigenvalues satisfy `normLapEigenvalues G i = 1 - G.adjEigenvalues i / r`. -/
theorem normLapEigenvalues_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 0 < r) (i : Fin (Fintype.card V)) :
    normLapEigenvalues G i = 1 - G.adjEigenvalues i / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  let φ : ℝ[X] →+* ℝ[X] :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (r : ℝ) * (1 - Polynomial.X))
  have hφ_comp : ∀ p : ℝ[X], φ p = p.comp (Polynomial.C (r : ℝ) * (1 - Polynomial.X)) :=
    fun p ↦ by rw [Polynomial.comp]; rfl
  have hmat : φ.mapMatrix (G.adjMatrix ℝ).charmatrix =
      Polynomial.C (-(r : ℝ)) • G.normLapMatrix.charmatrix := by
    refine Matrix.ext fun u v ↦ ?_
    rw [normLapMatrix_of_isRegularOfDegree hG hr]
    by_cases huv : u = v
    · subst huv
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
        SimpleGraph.adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, map_zero, sub_zero,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul, hφ_comp,
        Polynomial.X_comp]
      simp only [mul_zero, sub_zero, map_neg, map_one]; ring
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.charmatrix_apply_ne (G.adjMatrix ℝ) u v huv,
        Matrix.charmatrix_apply_ne (1 - (r : ℝ)⁻¹ • G.adjMatrix ℝ) u v huv,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne huv, zero_sub, neg_neg,
        smul_eq_mul, hφ_comp, ← Polynomial.C_neg, Polynomial.C_comp, ← Polynomial.C_mul]
      congr 1; field_simp [hr_ne]
  have hdet := congrArg Matrix.det hmat
  rw [← RingHom.map_det, ← Matrix.charpoly, Matrix.det_smul, ← Matrix.charpoly, hφ_comp,
    G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp] at hdet
  have hprod : ∏ j : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues j)).comp
          (Polynomial.C (r : ℝ) * (1 - Polynomial.X)) =
      Polynomial.C (-(r : ℝ)) ^ Fintype.card V *
        ∏ j : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (1 - G.adjEigenvalues j / (r : ℝ))) := by
    have hpow : Polynomial.C (-(r : ℝ)) ^ Fintype.card V =
        ∏ _j : Fin (Fintype.card V), Polynomial.C (-(r : ℝ)) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    ext k
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> field_simp [hr_ne] <;> ring
  rw [hprod] at hdet
  have hc_ne : (Polynomial.C (-(r : ℝ))) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hr_ne))
  have hcp : G.normLapMatrix.charpoly =
      ∏ j : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (1 - G.adjEigenvalues j / (r : ℝ))) :=
    (mul_right_inj' hc_ne).mp hdet.symm
  have hroots : Multiset.map (normLapEigenvalues G) Finset.univ.val =
      Multiset.map (fun j ↦ 1 - G.adjEigenvalues j / (r : ℝ)) Finset.univ.val := by
    rw [← roots_charpoly_normLapMatrix, hcp, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C
        (Multiset.map (fun j : Fin (Fintype.card V) ↦ 1 - G.adjEigenvalues j / (r : ℝ))
          Finset.univ.val)
  have hmono : Monotone (fun j : Fin (Fintype.card V) ↦ 1 - G.adjEigenvalues j / (r : ℝ)) :=
    fun a b hab ↦ sub_le_sub_left (div_le_div_of_nonneg_right (G.adjEigenvalues_antitone hab)
      hr_pos.le) 1
  exact congrFun (eq_of_monotone_of_multiset_map_eq (normLapEigenvalues_monotone G) hmono hroots) i

/-- For any `r`-regular graph `G` on a nonempty vertex set (connected or disconnected), the largest
adjacency eigenvalue `G.adjEigenvalues ⟨0, h⟩` equals `r`. -/
theorem adjEigenvalues_zero_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (h : 0 < Fintype.card V) :
    G.adjEigenvalues ⟨0, h⟩ = (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hbot : G = ⊥ := eq_bot_of_isRegularOfDegree_zero hG
    subst hbot
    have hadj0 : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext u v; simp
    have hz0 : (⊥ : SimpleGraph V).isHermitian_adjMatrix_real.eigenvalues = 0 :=
      (⊥ : SimpleGraph V).isHermitian_adjMatrix_real.eigenvalues_eq_zero_iff.mpr hadj0
    rw [(⊥ : SimpleGraph V).adjEigenvalues_def,
      ← (⊥ : SimpleGraph V).isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, hz0]
    simp
  · have hz := normLapEigenvalues_zero G h
    rw [normLapEigenvalues_of_isRegularOfDegree hG hr ⟨0, h⟩] at hz
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    exact (div_eq_one_iff_eq hr_ne).mp (by linarith)

/-- On a connected `r`-regular graph `G`, every adjacency eigenvalue after index `0` is strictly
less than `r`. -/
theorem adjEigenvalues_lt_of_connected_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hconn : G.Connected) (hG : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) (hi : i.val ≠ 0) :
    G.adjEigenvalues i < (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · by_cases hnt : Nontrivial V
    · exact absurd (hG.degree_eq hconn.nonempty.some ▸
        degree_pos_of_connected hconn hconn.nonempty.some) (lt_irrefl 0)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnt
      omega
  · have hpos := normLapEigenvalues_pos_of_connected hconn i hi
    rw [normLapEigenvalues_of_isRegularOfDegree hG hr i] at hpos
    exact (div_lt_one (Nat.cast_pos.mpr hr)).mp (by linarith)

/-- Two finite simple graphs are $\mathcal{L}$-cospectral if their normalized Laplacian matrices
have the same monic characteristic polynomial. -/
def AreNormLapCospectral {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  G.normLapMatrix.charpoly = H.normLapMatrix.charpoly

/-- Definitional expansion of `AreNormLapCospectral`. -/
theorem areNormLapCospectral_def {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    AreNormLapCospectral G H ↔ G.normLapMatrix.charpoly = H.normLapMatrix.charpoly := Iff.rfl

theorem AreNormLapCospectral.refl (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreNormLapCospectral G G := rfl

@[symm]
theorem AreNormLapCospectral.symm {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : AreNormLapCospectral G H) : AreNormLapCospectral H G := Eq.symm h

@[trans]
theorem AreNormLapCospectral.trans {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {K : SimpleGraph U} [DecidableRel K.Adj]
    (hGH : AreNormLapCospectral G H) (hHK : AreNormLapCospectral H K) :
    AreNormLapCospectral G K := Eq.trans hGH hHK

/-- Isomorphic finite simple graphs are $\mathcal{L}$-cospectral. -/
theorem Iso.areNormLapCospectral {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : AreNormLapCospectral G H := e.charpoly_normLapMatrix_eq

/-- $\mathcal{L}$-cospectral graphs have the same number of vertices. -/
theorem AreNormLapCospectral.card_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : AreNormLapCospectral G H) : Fintype.card V = Fintype.card W := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h

/-- Two finite simple graphs are $\mathcal{L}$-cospectral if and only if they have the same
multiset of normalized Laplacian eigenvalues. -/
theorem areNormLapCospectral_iff_multiset_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    AreNormLapCospectral G H ↔
      Multiset.map (normLapEigenvalues G) Finset.univ.val =
        Multiset.map (normLapEigenvalues H) Finset.univ.val := by
  constructor
  · intro h
    rw [← roots_charpoly_normLapMatrix, ← roots_charpoly_normLapMatrix, h]
  · intro hm
    rw [areNormLapCospectral_def, charpoly_normLapMatrix_eq_prod, charpoly_normLapMatrix_eq_prod,
      Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_map, Function.comp_def] using
      congrArg (fun m : Multiset ℝ ↦ (Multiset.map (fun μ ↦ Polynomial.X - Polynomial.C μ) m).prod)
        hm

/-- $\mathcal{L}$-cospectral graphs have identical ordered normalized Laplacian eigenvalue tuples
along `finCongr`. -/
theorem AreNormLapCospectral.normLapEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : AreNormLapCospectral G H) (i : Fin (Fintype.card V)) :
    normLapEigenvalues G i = normLapEigenvalues H (finCongr h.card_eq i) := by
  have hm := (areNormLapCospectral_iff_multiset_eq G H).mp h
  have hcongr : Multiset.map (finCongr h.card_eq)
      (Finset.univ : Finset (Fin (Fintype.card V))).val =
      (Finset.univ : Finset (Fin (Fintype.card W))).val :=
    congrArg Finset.val (Finset.map_univ_equiv (finCongr h.card_eq))
  have hm' : Multiset.map (normLapEigenvalues G) Finset.univ.val =
      Multiset.map (normLapEigenvalues H ∘ finCongr h.card_eq) Finset.univ.val := by
    rw [← Multiset.map_map, hcongr, hm]
  have hmono : Monotone (normLapEigenvalues H ∘ finCongr h.card_eq) :=
    fun a b hab ↦ normLapEigenvalues_monotone H (by simpa using hab)
  exact congrFun (eq_of_monotone_of_multiset_map_eq (normLapEigenvalues_monotone G) hmono hm') i

private lemma sum_one_sub_normLapEigenvalues_sq_of_isRegularOfDegree
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 0 < r) :
    ∑ i : Fin (Fintype.card V), (1 - normLapEigenvalues G i) ^ 2 =
      (Fintype.card V : ℝ) / (r : ℝ) := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hterm : ∀ i : Fin (Fintype.card V),
      (1 - normLapEigenvalues G i) ^ 2 = (G.adjEigenvalues i) ^ 2 / (r : ℝ) ^ 2 := fun i ↦ by
    rw [normLapEigenvalues_of_isRegularOfDegree hG hr i]; ring
  simp_rw [hterm, ← Finset.sum_div]
  let hA := G.isHermitian_adjMatrix_real
  have hcfc : cfc (fun x : ℝ ↦ x ^ 2) (G.adjMatrix ℝ) = (G.adjMatrix ℝ) ^ 2 :=
    cfc_pow_id (G.adjMatrix ℝ) 2 hA.isSelfAdjoint
  have htr_cfc := hA.trace_cfc (fun x : ℝ ↦ x ^ 2)
  rw [hcfc, sq] at htr_cfc
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr_cfc
  have hsum_eig : ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 2 =
      ∑ v : V, (hA.eigenvalues v) ^ 2 := by
    rw [G.adjEigenvalues_def]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦
      by simp [Matrix.IsHermitian.eigenvalues]).symm
  have htr_adj : (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = (Fintype.card V : ℝ) * (r : ℝ) := by
    rw [Matrix.trace]
    have hdiag : ∀ u : V, (G.adjMatrix ℝ * G.adjMatrix ℝ) u u = (r : ℝ) := fun u ↦ by
      rw [Matrix.mul_apply, ← hG.degree_eq u, G.degree_eq_sum_if_adj]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, hadj, G.adj_comm]
    simp [hdiag]
  rw [hsum_eig, ← htr_cfc, htr_adj]
  field_simp [hr_ne]

/-- Two $\mathcal{L}$-cospectral regular graphs on nonempty vertex sets have the same regularity
degree. -/
theorem AreNormLapCospectral.deg_eq_of_isRegularOfDegree {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r₁ r₂ : ℕ}
    (hG : G.IsRegularOfDegree r₁) (hH : H.IsRegularOfDegree r₂)
    (hcos : AreNormLapCospectral G H) :
    r₁ = r₂ := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Fintype.card W : ℝ) = Fintype.card V := by exact_mod_cast hcos.card_eq.symm
  have hm := (areNormLapCospectral_iff_multiset_eq G H).mp hcos
  have htr_eq : G.normLapMatrix.trace = H.normLapMatrix.trace := by
    rw [← sum_normLapEigenvalues_eq_trace, ← sum_normLapEigenvalues_eq_trace,
      Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, hm]
  rw [G.trace_normLapMatrix, H.trace_normLapMatrix] at htr_eq
  simp only [hG.degree_eq, hH.degree_eq, Finset.sum_const, Finset.card_univ] at htr_eq
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · by_cases hr₂ : r₂ = 0
    · exact hr₂.symm
    · simp only [↓reduceIte, hr₂, nsmul_eq_mul, mul_one, mul_zero, hcard] at htr_eq
      linarith
  · have hr₂ : 0 < r₂ := by
      by_contra h0
      have hr₂0 : r₂ = 0 := Nat.eq_zero_of_not_pos h0
      simp only [hr₁.ne', hr₂0, ↓reduceIte, nsmul_eq_mul, mul_one, mul_zero] at htr_eq
      linarith
    have hsq_eq : ∑ i : Fin (Fintype.card V), (1 - normLapEigenvalues G i) ^ 2 =
        ∑ j : Fin (Fintype.card W), (1 - normLapEigenvalues H j) ^ 2 := by
      rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
      simpa only [Multiset.map_map, Function.comp_def] using
        congrArg (fun m : Multiset ℝ ↦ (Multiset.map (fun μ ↦ (1 - μ) ^ 2) m).sum) hm
    rw [sum_one_sub_normLapEigenvalues_sq_of_isRegularOfDegree hG hr₁,
      sum_one_sub_normLapEigenvalues_sq_of_isRegularOfDegree hH hr₂, hcard] at hsq_eq
    have hr₁_ne : (r₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr₁).ne'
    have hr₂_ne : (r₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr₂).ne'
    have heq_real : (r₁ : ℝ) = (r₂ : ℝ) := by field_simp [hr₁_ne, hr₂_ne] at hsq_eq; nlinarith
    exact_mod_cast heq_real

/-- Two $\mathcal{L}$-cospectral regular graphs have the same number of edges. -/
theorem AreNormLapCospectral.card_edgeFinset_eq_of_isRegularOfDegree {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r₁ r₂ : ℕ}
    (hG : G.IsRegularOfDegree r₁) (hH : H.IsRegularOfDegree r₂)
    (hcos : AreNormLapCospectral G H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have hsumG := G.sum_degrees_eq_twice_card_edges
  have hsumH := H.sum_degrees_eq_twice_card_edges
  simp only [hG.degree_eq, hH.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    at hsumG hsumH
  by_cases hne : Nonempty V
  · have hr : r₁ = r₂ := hcos.deg_eq_of_isRegularOfDegree hG hH
    rw [hcos.card_eq, hr] at hsumG; omega
  · have hcV : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    have hcW : Fintype.card W = 0 := hcos.card_eq.symm.trans hcV
    rw [hcV, zero_mul] at hsumG; rw [hcW, zero_mul] at hsumH; omega

end NormLapSpectrum

/-! ### 3. Degree Kirchhoff Index and Kemeny's Constant Spectral Formulas -/

section KirchhoffAndKemeny

/-- The degree Kirchhoff index `Kf*(G) = (1 / 2) ∑_{u, v} d(u) r*_{u,v} d(v)` of a finite simple
graph `G`, weighted by unit-conductance effective resistances. -/
noncomputable def degreeKirchhoffIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    ((G.neighborSet u).ncard : ℝ) * G.effectiveResistance 1 u v * ((G.neighborSet v).ncard : ℝ)

/-- Definitional expansion of `degreeKirchhoffIndex`. -/
theorem degreeKirchhoffIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    degreeKirchhoffIndex G =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        ((G.neighborSet u).ncard : ℝ) * G.effectiveResistance 1 u v *
          ((G.neighborSet v).ncard : ℝ) := rfl

/-- Degree-sum form of `degreeKirchhoffIndex` using `SimpleGraph.degree`. -/
theorem degreeKirchhoffIndex_eq_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeKirchhoffIndex G =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (G.degree u : ℝ) * G.effectiveResistance 1 u v * (G.degree v : ℝ) := by
  simp only [degreeKirchhoffIndex_def, G.ncard_neighborSet]

/-- Ordered-pair sum form `Kf*(G) = ∑_{i < j} d_i r*_{i,j} d_j` for a graph on `Fin n`. -/
theorem degreeKirchhoffIndex_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    degreeKirchhoffIndex G =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (G.degree i : ℝ) * G.effectiveResistance 1 i j * (G.degree j : ℝ) := by
  let f : Fin n → Fin n → ℝ := fun i j ↦
    (G.degree i : ℝ) * G.effectiveResistance 1 i j * (G.degree j : ℝ)
  have hself : ∀ i : Fin n, f i i = 0 := fun i ↦ by
    simp [f, SimpleGraph.effectiveResistance_def]
  have hsymm : ∀ i j : Fin n, f i j = f j i := fun i j ↦ by
    simp only [f, SimpleGraph.effectiveResistance_def,
      (G.resistorNetwork 1).effectiveResistance_symm i j]
    ring
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, f i j =
      (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
        ∑ j ∈ Finset.univ.filter (· < i), f i j := fun i ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt]
      at hj
    rw [le_antisymm hj.2 hj.1, hself]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs <;> [exact hsymm j i; rfl]
  rw [degreeKirchhoffIndex_eq_sum_degree]
  change (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, f i j =
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]
  ring

/-- Spectral formula for Kemeny's constant of a connected finite simple graph:
`K(G) = ∑_{i ≠ 0} (normLapEigenvalues G i)⁻¹`. -/
theorem kemenyConstant_eq_sum_inv_normLapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.kemenyConstant =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
        (normLapEigenvalues G i)⁻¹ := by
  rw [SimpleGraph.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hG,
    Matrix.hermitianPseudoInverse_def,
    G.isHermitian_normLapMatrix.trace_cfc (fun x : ℝ ↦ x⁻¹)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm.trans Fin.revPerm
  have hsum : ∑ v : V, (G.isHermitian_normLapMatrix.eigenvalues v)⁻¹ =
      ∑ i : Fin (Fintype.card V), (normLapEigenvalues G i)⁻¹ :=
    Fintype.sum_equiv e _ _ fun v ↦ by simp [e, Matrix.IsHermitian.eigenvalues]
  rw [hsum]
  have : Nonempty V := hG.nonempty
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  let i₀ : Fin (Fintype.card V) := ⟨0, hcard⟩
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0) =
      Finset.univ.erase i₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, i₀,
      Fin.ext_iff, and_true]
  rw [hfilt, ← Finset.add_sum_erase Finset.univ (fun i ↦ (normLapEigenvalues G i)⁻¹)
    (Finset.mem_univ i₀), normLapEigenvalues_zero G hcard, inv_zero, zero_add]

/-- On any connected finite simple graph `G`, the degree Kirchhoff index equals
`2 * |E(G)| * K(G)`. -/
theorem degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    degreeKirchhoffIndex G = 2 * (G.edgeFinset.card : ℝ) * G.kemenyConstant := by
  by_cases hnt : Nontrivial V
  · obtain ⟨v₀⟩ := hG.nonempty
    have hdeg : 0 < (G.neighborFinset v₀).card := by
      rw [G.card_neighborFinset_eq_degree]; exact degree_pos_of_connected hG v₀
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdeg
    have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
    have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(v₀, w₀), G.mem_edgeFinset.mpr hadj⟩)
    rw [SimpleGraph.kemenyConstant_eq_sum_degree_mul_effectiveResistance hG,
      degreeKirchhoffIndex_eq_sum_degree]
    have hmul : 2 * (G.edgeFinset.card : ℝ) * ((1 / (4 * (G.edgeFinset.card : ℝ))) *
        ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * G.effectiveResistance 1 i j) =
        (1 / 2 : ℝ) *
          ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * G.effectiveResistance 1 i j := by
      field_simp [hm_pos.ne']; ring
    rw [hmul]
    exact congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [SimpleGraph.kemenyConstant_of_subsingleton, mul_zero, degreeKirchhoffIndex_eq_sum_degree]
    suffices ∑ u : V, ∑ v : V, (G.degree u : ℝ) * G.effectiveResistance 1 u v * (G.degree v : ℝ) =
        0 by rw [this, mul_zero]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Subsingleton.elim u v, SimpleGraph.effectiveResistance_def,
      (G.resistorNetwork 1).effectiveResistance_self, mul_zero, zero_mul]

/-- **Chen–Zhang formula** for the degree Kirchhoff index of a connected finite simple graph:
`Kf*(G) = 2 * |E(G)| * ∑_{i ≠ 0} (normLapEigenvalues G i)⁻¹`. -/
theorem degreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    degreeKirchhoffIndex G =
      2 * (G.edgeFinset.card : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          (normLapEigenvalues G i)⁻¹ := by
  rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant hG,
    kemenyConstant_eq_sum_inv_normLapEigenvalues hG]

end KirchhoffAndKemeny

/-! ### 4. Block Determinants and Polynomial Uniqueness -/

section BlockDeterminant

/-- Schur-complement determinant expansion around an invertible top-left block `U`:
`det [U, V; W, X] = det U * det (X - W * U⁻¹ * V)`. -/
theorem det_fromBlocks_of_isUnit_left {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] {U : Matrix m m R} (V : Matrix m n R) (W : Matrix n m R)
    (X : Matrix n n R) (hU : IsUnit U) :
    (Matrix.fromBlocks U V W X).det = U.det * (X - W * U⁻¹ * V).det := by
  cases hU.nonempty_invertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Schur-complement determinant expansion around an invertible bottom-right block `X`:
`det [U, V; W, X] = det X * det (U - V * X⁻¹ * W)`. -/
theorem det_fromBlocks_of_isUnit_right {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (U : Matrix m m R) (V : Matrix m n R) (W : Matrix n m R)
    {X : Matrix n n R} (hX : IsUnit X) :
    (Matrix.fromBlocks U V W X).det = X.det * (U - V * X⁻¹ * W).det := by
  cases hX.nonempty_invertible
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- Single-commutator `2 × 2` block determinant formula: if `U` and `W` commute, then
`det [U, V; W, X] = det (U * X - W * V)`. -/
theorem det_fromBlocks_of_commute {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U V W X : Matrix n n R} (hUW : Commute U W) :
    (Matrix.fromBlocks U V W X).det = (U * X - W * V).det :=
  Matrix.det_fromBlocks_of_commute_left hUW

/-- Two real polynomials that agree at every `x > B` are equal. -/
theorem eq_of_forall_gt_eval_eq {P Q : ℝ[X]} (B : ℝ)
    (h : ∀ x : ℝ, B < x → P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let k : ℕ := (P - Q).natDegree + 1
  let f : ℕ → ℝ := fun m ↦ B + 1 + (m : ℝ)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have : (a : ℝ) = (b : ℝ) := by dsimp [f] at hab; linarith
    exact_mod_cast this
  have hmem : (Finset.range k).image f ⊆ (P - Q).roots.toFinset := fun x hx ↦ by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    exact h (f m) (by dsimp [f]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcard1 : k ≤ (P - Q).roots.toFinset.card := by
    simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hmem
  have hcard2 : (P - Q).roots.toFinset.card ≤ (P - Q).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q))
  omega

end BlockDeterminant

/-! ### 5. Matrix Coronal, Generalized Coronal, and Rank-One Updates -/

section MatrixCoronal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The coronal `χ_M(x) = 1ᵀ (x I - M)⁻¹ 1` of an `n × n` real matrix `M` at `x : ℝ`. -/
noncomputable def matrixCoronal (M : Matrix n n ℝ) (x : ℝ) : ℝ :=
  allOnesVec n ⬝ᵥ ((x • 1 - M)⁻¹ *ᵥ allOnesVec n)

/-- Definitional expansion of `matrixCoronal`. -/
theorem matrixCoronal_def (M : Matrix n n ℝ) (x : ℝ) :
    matrixCoronal M x = allOnesVec n ⬝ᵥ ((x • 1 - M)⁻¹ *ᵥ allOnesVec n) := rfl

/-- Entry-sum representation of `matrixCoronal`: `χ_M(x)` is the sum of all entries of
`(x • 1 - M)⁻¹`. -/
theorem matrixCoronal_eq_sum (M : Matrix n n ℝ) (x : ℝ) :
    matrixCoronal M x = ∑ i : n, ∑ j : n, (x • (1 : Matrix n n ℝ) - M)⁻¹ i j := by
  simp [matrixCoronal_def, dotProduct, Matrix.mulVec]

/-- The generalized coronal `χ_M(x, α) = 1ᵀ (x I - M ⊙ (α J + (1 - α) I))⁻¹ 1` of an `n × n`
real matrix `M`. -/
noncomputable def genMatrixCoronal (M : Matrix n n ℝ) (x α : ℝ) : ℝ :=
  allOnesVec n ⬝ᵥ ((x • 1 - M ⊙ (α • allOnesMatrix n + (1 - α) • 1))⁻¹ *ᵥ allOnesVec n)

/-- Definitional expansion of `genMatrixCoronal`. -/
theorem genMatrixCoronal_def (M : Matrix n n ℝ) (x α : ℝ) :
    genMatrixCoronal M x α =
      allOnesVec n ⬝ᵥ ((x • 1 - M ⊙ (α • allOnesMatrix n + (1 - α) • 1))⁻¹ *ᵥ allOnesVec n) :=
  rfl

/-- `genMatrixCoronal M x α` equals `matrixCoronal` applied to `M ⊙ (α J + (1 - α) I)`. -/
theorem genMatrixCoronal_eq_matrixCoronal (M : Matrix n n ℝ) (x α : ℝ) :
    genMatrixCoronal M x α = matrixCoronal (M ⊙ (α • allOnesMatrix n + (1 - α) • 1)) x := rfl

/-- At `α = 1`, the generalized coronal `genMatrixCoronal M x 1` reduces to `matrixCoronal M x`. -/
@[simp, grind =]
theorem genMatrixCoronal_one (M : Matrix n n ℝ) (x : ℝ) :
    genMatrixCoronal M x 1 = matrixCoronal M x := by
  have hhad : M ⊙ ((1 : ℝ) • allOnesMatrix n + (1 - 1 : ℝ) • (1 : Matrix n n ℝ)) = M := by
    ext i j; simp
  rw [genMatrixCoronal_eq_matrixCoronal, hhad]

omit [DecidableEq n] in
/-- Rectangular all-ones sandwich identity `J_{m×n} B J_{n×m} = (1ᵀ B 1) • J_m`. -/
theorem onesBlock_mul_mul_onesBlock {m : Type*} (B : Matrix n n ℝ) :
    (Matrix.of fun (_ : m) (_ : n) ↦ (1 : ℝ)) * B *
        (Matrix.of fun (_ : n) (_ : m) ↦ (1 : ℝ)) =
      (allOnesVec n ⬝ᵥ (B *ᵥ allOnesVec n)) • allOnesMatrix m := by
  ext i j; simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.sum_comm]

/-- If every row of `M` sums to `t` (`M *ᵥ 1 = t • 1`) and `x • 1 - M` is invertible on a nonempty
index type `n`, then `x ≠ t`. -/
theorem ne_of_mulVec_allOnesVec_of_isUnit [Nonempty n] {M : Matrix n n ℝ} {x t : ℝ}
    (hrow : M *ᵥ allOnesVec n = t • allOnesVec n)
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - M)) : x ≠ t := by
  rintro rfl
  let B : Matrix n n ℝ := x • (1 : Matrix n n ℝ) - M
  have hmul : B *ᵥ allOnesVec n = 0 := by
    dsimp [B]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hrow, sub_self]
  have hinv := congrArg (B⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hu),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact one_ne_zero (congrFun hinv ‹Nonempty n›.some)

/-- Constant-row-sum resolvent action: if `M *ᵥ 1 = t • 1` and `IsUnit (x • 1 - M)`, then
`(x • 1 - M)⁻¹ *ᵥ 1 = (x - t)⁻¹ • 1`. -/
theorem inv_sub_mulVec_allOnesVec_of_rowSum {M : Matrix n n ℝ} {x t : ℝ}
    (hrow : M *ᵥ allOnesVec n = t • allOnesVec n)
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - M)) :
    (x • (1 : Matrix n n ℝ) - M)⁻¹ *ᵥ allOnesVec n = (x - t)⁻¹ • allOnesVec n := by
  by_cases hne : Nonempty n
  · have hxt : x - t ≠ 0 := sub_ne_zero.mpr (ne_of_mulVec_allOnesVec_of_isUnit hrow hu)
    let B : Matrix n n ℝ := x • (1 : Matrix n n ℝ) - M
    have hmul : B *ᵥ allOnesVec n = (x - t) • allOnesVec n := by
      dsimp [B]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hrow, ← sub_smul]
    have hinv := congrArg (B⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hu),
      Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
    calc B⁻¹ *ᵥ allOnesVec n
        = (x - t)⁻¹ • ((x - t) • (B⁻¹ *ᵥ allOnesVec n)) := by
          rw [smul_smul, inv_mul_cancel₀ hxt, one_smul]
      _ = (x - t)⁻¹ • allOnesVec n := by rw [← hinv]
  · have : IsEmpty n := not_nonempty_iff.mp hne
    ext i; exact isEmptyElim i

/-- Constant-row-sum coronal formula: if `M *ᵥ 1 = t • 1` and `IsUnit (x • 1 - M)`, then
`matrixCoronal M x = (Fintype.card n : ℝ) / (x - t)`. -/
theorem matrixCoronal_of_mulVec_allOnesVec {M : Matrix n n ℝ} {x t : ℝ}
    (hrow : M *ᵥ allOnesVec n = t • allOnesVec n)
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - M)) :
    matrixCoronal M x = (Fintype.card n : ℝ) / (x - t) := by
  rw [matrixCoronal_def, inv_sub_mulVec_allOnesVec_of_rowSum hrow hu, dotProduct_smul,
    dotProduct_allOnesVec_self, smul_eq_mul, inv_mul_eq_div]

/-- For an `r`-regular graph `G` of positive degree `0 < r`, Hadamard multiplication of
`G.normLapMatrix` by `α • J + (1 - α) • 1` yields `(1 - α) • 1 + α • G.normLapMatrix`. -/
theorem normLapMatrix_hadamard_of_isRegularOfDegree {G : SimpleGraph n} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 0 < r) (α : ℝ) :
    G.normLapMatrix ⊙ (α • allOnesMatrix n + (1 - α) • (1 : Matrix n n ℝ)) =
      (1 - α) • 1 + α • G.normLapMatrix := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hdu : 0 < G.degree u := by rw [hG.degree_eq u]; exact hr
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      allOnesMatrix_apply, G.normLapMatrix_apply_self_of_degree_pos hdu, smul_eq_mul]
    ring
  · simp [huv, Matrix.one_apply_ne, mul_comm]

/-- For any `r`-regular graph `G`, the all-ones vector lies in the kernel of `G.normLapMatrix`. -/
theorem normLapMatrix_mulVec_allOnesVec_of_isRegularOfDegree {G : SimpleGraph n}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.normLapMatrix *ᵥ allOnesVec n = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hbot : G = ⊥ := eq_bot_of_isRegularOfDegree_zero hG
    subst hbot
    rw [SimpleGraph.normLapMatrix_bot, Matrix.zero_mulVec]
  · have hr_ne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)).ne'
    have hsqrt : (fun v : n ↦ Real.sqrt (G.degree v)) = Real.sqrt (r : ℝ) • allOnesVec n := by
      ext v; simp [hG.degree_eq v]
    have h0 := G.normLapMatrix_mulVec_sqrtDeg_eq_zero
    rw [hsqrt, Matrix.mulVec_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hr_ne

/-- Generalized coronal of the normalized Laplacian of an `r`-regular graph of positive degree:
`genMatrixCoronal G.normLapMatrix x α = |V| / (x + α - 1)`. -/
theorem genMatrixCoronal_normLapMatrix {G : SimpleGraph n} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 0 < r) {x α : ℝ}
    (hu : IsUnit (x • 1 - G.normLapMatrix ⊙ (α • allOnesMatrix n + (1 - α) • 1))) :
    genMatrixCoronal G.normLapMatrix x α = (Fintype.card n : ℝ) / (x + α - 1) := by
  have hrow : (G.normLapMatrix ⊙ (α • allOnesMatrix n + (1 - α) • 1)) *ᵥ allOnesVec n =
      (1 - α) • allOnesVec n := by
    rw [normLapMatrix_hadamard_of_isRegularOfDegree hG hr α, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      normLapMatrix_mulVec_allOnesVec_of_isRegularOfDegree hG, smul_zero, add_zero]
  rw [genMatrixCoronal_eq_matrixCoronal, matrixCoronal_of_mulVec_allOnesVec hrow hu]
  congr 1; ring

/-- Coronal of a scalar multiple `k • G.normLapMatrix` for an `r`-regular graph `G`:
`matrixCoronal (k • G.normLapMatrix) x = |V| / x`. -/
theorem matrixCoronal_smul_normLapMatrix_of_isRegularOfDegree {G : SimpleGraph n}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) {k x : ℝ}
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - k • G.normLapMatrix)) :
    matrixCoronal (k • G.normLapMatrix) x = (Fintype.card n : ℝ) / x := by
  have hrow : (k • G.normLapMatrix) *ᵥ allOnesVec n = (0 : ℝ) • allOnesVec n := by
    rw [Matrix.smul_mulVec, normLapMatrix_mulVec_allOnesVec_of_isRegularOfDegree hG, smul_zero,
      zero_smul]
  simpa using matrixCoronal_of_mulVec_allOnesVec hrow hu

omit [DecidableEq n] in
/-- For an `r`-regular graph `G`, `G.adjMatrix ℝ *ᵥ allOnesVec n = (r : ℝ) • allOnesVec n`. -/
theorem adjMatrix_mulVec_allOnesVec_of_isRegularOfDegree {G : SimpleGraph n} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.adjMatrix ℝ *ᵥ allOnesVec n = (r : ℝ) • allOnesVec n := by
  ext u
  simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ← G.degree_eq_sum_if_adj,
    hG.degree_eq u]

/-- Adjacency coronal of an `r`-regular graph: `matrixCoronal (G.adjMatrix ℝ) x = |V| / (x - r)`. -/
theorem matrixCoronal_adjMatrix {G : SimpleGraph n} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) {x : ℝ}
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - G.adjMatrix ℝ)) :
    matrixCoronal (G.adjMatrix ℝ) x = (Fintype.card n : ℝ) / (x - (r : ℝ)) :=
  matrixCoronal_of_mulVec_allOnesVec (adjMatrix_mulVec_allOnesVec_of_isRegularOfDegree hG) hu

/-- Coronal of a scaled combinatorial Laplacian `k • G.lapMatrix ℝ` equals `(Fintype.card n) / x`.
-/
theorem matrixCoronal_smul_lapMatrix_eq_div {G : SimpleGraph n} [DecidableRel G.Adj] {k x : ℝ}
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - k • G.lapMatrix ℝ)) :
    matrixCoronal (k • G.lapMatrix ℝ) x = (Fintype.card n : ℝ) / x := by
  have h0 : G.lapMatrix ℝ *ᵥ allOnesVec n = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
  have hrow : (k • G.lapMatrix ℝ) *ᵥ allOnesVec n = (0 : ℝ) • allOnesVec n := by
    rw [Matrix.smul_mulVec, h0, smul_zero, zero_smul]
  simpa using matrixCoronal_of_mulVec_allOnesVec hrow hu

/-- Combinatorial Laplacian coronal of any finite simple graph:
`matrixCoronal (G.lapMatrix ℝ) x = |V| / x`. -/
theorem matrixCoronal_lapMatrix {G : SimpleGraph n} [DecidableRel G.Adj] {x : ℝ}
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - G.lapMatrix ℝ)) :
    matrixCoronal (G.lapMatrix ℝ) x = (Fintype.card n : ℝ) / x := by
  simpa using matrixCoronal_smul_lapMatrix_eq_div (k := 1) (by simpa using hu)

/-- Scaling invariance of the combinatorial Laplacian coronal:
`matrixCoronal (k • G.lapMatrix ℝ) x = matrixCoronal (G.lapMatrix ℝ) x`. -/
theorem matrixCoronal_smul_lapMatrix {G : SimpleGraph n} [DecidableRel G.Adj] {k x : ℝ}
    (hu₁ : IsUnit (x • (1 : Matrix n n ℝ) - G.lapMatrix ℝ))
    (hu₂ : IsUnit (x • (1 : Matrix n n ℝ) - k • G.lapMatrix ℝ)) :
    matrixCoronal (k • G.lapMatrix ℝ) x = matrixCoronal (G.lapMatrix ℝ) x := by
  rw [matrixCoronal_smul_lapMatrix_eq_div hu₂, matrixCoronal_lapMatrix hu₁]

/-- Rank-one all-ones determinant update:
`det (A + α • J_n) = det A + α * (1ᵀ adj(A) 1)`. -/
theorem det_add_smul_allOnesMatrix (A : Matrix n n ℝ) (α : ℝ) :
    (A + α • allOnesMatrix n).det =
      A.det + α * (allOnesVec n ⬝ᵥ (A.adjugate *ᵥ allOnesVec n)) := by
  have hsmul : α • allOnesMatrix n = Matrix.vecMulVec (α • allOnesVec n) (allOnesVec n) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hsmul, Matrix.det_add_vecMulVec_adjugate, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Subtracted rank-one all-ones determinant update:
`det (A - α • J_n) = det A - α * (1ᵀ adj(A) 1)`. -/
theorem det_sub_smul_allOnesMatrix (A : Matrix n n ℝ) (α : ℝ) :
    (A - α • allOnesMatrix n).det =
      A.det - α * (allOnesVec n ⬝ᵥ (A.adjugate *ᵥ allOnesVec n)) := by
  simpa [sub_eq_add_neg, neg_smul, neg_mul] using det_add_smul_allOnesMatrix A (-α)

/-- Characteristic-matrix rank-one determinant formula in terms of `matrixCoronal`:
when `IsUnit (x • 1 - A)`,
`det (x • 1 - A - α • J_n) = (1 - α * matrixCoronal A x) * det (x • 1 - A)`. -/
theorem det_charmatrix_sub_smul_allOnesMatrix (A : Matrix n n ℝ) (x α : ℝ)
    (hu : IsUnit (x • (1 : Matrix n n ℝ) - A)) :
    (x • (1 : Matrix n n ℝ) - A - α • allOnesMatrix n).det =
      (1 - α * matrixCoronal A x) * (x • (1 : Matrix n n ℝ) - A).det := by
  let B : Matrix n n ℝ := x • (1 : Matrix n n ℝ) - A
  have hadj : B.adjugate = B.det • B⁻¹ := by
    symm
    calc B.det • B⁻¹
        = B⁻¹ * (B * B.adjugate) := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = (B⁻¹ * B) * B.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = B.adjugate := by
          rw [Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hu), Matrix.one_mul]
  change (B - α • allOnesMatrix n).det = (1 - α * matrixCoronal A x) * B.det
  rw [det_sub_smul_allOnesMatrix, hadj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← matrixCoronal_def]
  ring

private lemma mul_inv_candidate_smul_one_sub_smul_allOnesMatrix {c d : ℝ}
    (hc : c ≠ 0) (hcnd : c - (Fintype.card n : ℝ) * d ≠ 0) :
    (c • (1 : Matrix n n ℝ) - d • allOnesMatrix n) *
        (c⁻¹ • (1 : Matrix n n ℝ) +
          (d / (c * (c - (Fintype.card n : ℝ) * d))) • allOnesMatrix n) = 1 := by
  set β : ℝ := d / (c * (c - (Fintype.card n : ℝ) * d))
  have hmul : (c • (1 : Matrix n n ℝ) - d • allOnesMatrix n) *
      (c⁻¹ • (1 : Matrix n n ℝ) + β • allOnesMatrix n) =
      (c * c⁻¹) • (1 : Matrix n n ℝ) +
        (c * β - d * c⁻¹ - d * β * (Fintype.card n : ℝ)) • allOnesMatrix n := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, allOnesMatrix_mul_allOnesMatrix, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcoeff : c * β - d * c⁻¹ - d * β * (Fintype.card n : ℝ) = 0 := by
    have h1 : c * β - d * β * (Fintype.card n : ℝ) =
        (c - (Fintype.card n : ℝ) * d) * (d / ((c - (Fintype.card n : ℝ) * d) * c)) := by
      dsimp [β]
      rw [mul_comm c (c - (Fintype.card n : ℝ) * d)]
      ring
    rw [sub_right_comm, h1, ← mul_div_assoc, mul_div_mul_left d c hcnd, div_eq_mul_inv, sub_self]
  rw [hmul, mul_inv_cancel₀ hc, one_smul, hcoeff, zero_smul, add_zero]

/-- `c • 1 - d • allOnesMatrix n` is invertible whenever `c ≠ 0` and
`c - (Fintype.card n : ℝ) * d ≠ 0`. -/
theorem isUnit_smul_one_sub_smul_allOnesMatrix {c d : ℝ}
    (hc : c ≠ 0) (hcnd : c - (Fintype.card n : ℝ) * d ≠ 0) :
    IsUnit (c • (1 : Matrix n n ℝ) - d • allOnesMatrix n) := by
  have hdet := congrArg Matrix.det
    (mul_inv_candidate_smul_one_sub_smul_allOnesMatrix (n := n) hc hcnd)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- Explicit inverse of `c • 1 - d • allOnesMatrix n` when `c ≠ 0` and
`c - (Fintype.card n : ℝ) * d ≠ 0`:
`(c • 1 - d • J_n)⁻¹ = c⁻¹ • 1 + (d / (c * (c - n * d))) • J_n`. -/
theorem inv_smul_one_sub_smul_allOnesMatrix {c d : ℝ}
    (hc : c ≠ 0) (hcnd : c - (Fintype.card n : ℝ) * d ≠ 0) :
    (c • (1 : Matrix n n ℝ) - d • allOnesMatrix n)⁻¹ =
      c⁻¹ • (1 : Matrix n n ℝ) +
        (d / (c * (c - (Fintype.card n : ℝ) * d))) • allOnesMatrix n :=
  Matrix.inv_eq_right_inv (mul_inv_candidate_smul_one_sub_smul_allOnesMatrix hc hcnd)

/-- Variant of `inv_smul_one_sub_smul_allOnesMatrix` with `c ≠ (Fintype.card n : ℝ) * d` and
`1 / c` scalar notation. -/
theorem inv_smul_one_sub_smul_allOnesMatrix' {c d : ℝ}
    (hc : c ≠ 0) (hcnd : c ≠ (Fintype.card n : ℝ) * d) :
    (c • (1 : Matrix n n ℝ) - d • allOnesMatrix n)⁻¹ =
      (1 / c) • (1 : Matrix n n ℝ) +
        (d / (c * (c - (Fintype.card n : ℝ) * d))) • allOnesMatrix n := by
  rw [one_div, inv_smul_one_sub_smul_allOnesMatrix hc (sub_ne_zero.mpr hcnd)]

end MatrixCoronal

/-! ### 6. Hoffman's Polynomial and Universal Regular-Graph Determinant Lemmas -/

section HoffmanAndRegularDet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hoffman's polynomial** of a finite simple graph `G` with target degree parameter `r`:
`P(X) = |V| • ∏_{μ ∈ spec(A(G)) \ {r}} (r - μ)⁻¹ * (X - μ)`. -/
noncomputable def hoffmanPolynomial (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : ℝ[X] :=
  (Fintype.card V : ℝ) •
    ∏ μ ∈ (G.adjMatrix ℝ).charpoly.roots.toFinset.erase (r : ℝ),
      Polynomial.C ((r : ℝ) - μ)⁻¹ * (Polynomial.X - Polynomial.C μ)

/-- Definitional expansion of `hoffmanPolynomial`. -/
theorem hoffmanPolynomial_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    hoffmanPolynomial G r =
      (Fintype.card V : ℝ) •
        ∏ μ ∈ (G.adjMatrix ℝ).charpoly.roots.toFinset.erase (r : ℝ),
          Polynomial.C ((r : ℝ) - μ)⁻¹ * (Polynomial.X - Polynomial.C μ) := rfl

/-- Evaluating `hoffmanPolynomial G r` at `r` yields `Fintype.card V`. -/
@[simp, grind =]
theorem eval_hoffmanPolynomial_self (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (hoffmanPolynomial G r).eval (r : ℝ) = (Fintype.card V : ℝ) := by
  rw [hoffmanPolynomial_def, Polynomial.eval_smul, Polynomial.eval_prod, smul_eq_mul]
  have hprod : (∏ μ ∈ (G.adjMatrix ℝ).charpoly.roots.toFinset.erase (r : ℝ),
      (Polynomial.C ((r : ℝ) - μ)⁻¹ * (Polynomial.X - Polynomial.C μ)).eval (r : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun μ hμ ↦ ?_
    have hne : (r : ℝ) - μ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm
    simp [inv_mul_cancel₀ hne]
  rw [hprod, mul_one]

/-- `hoffmanPolynomial G r` vanishes at every root `μ ≠ r` of `(G.adjMatrix ℝ).charpoly`. -/
theorem eval_hoffmanPolynomial_of_mem_roots_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} {μ : ℝ} (hμ : μ ∈ (G.adjMatrix ℝ).charpoly.roots) (hne : μ ≠ (r : ℝ)) :
    (hoffmanPolynomial G r).eval μ = 0 := by
  rw [hoffmanPolynomial_def, Polynomial.eval_smul, Polynomial.eval_prod, smul_eq_mul]
  have hmem : μ ∈ (G.adjMatrix ℝ).charpoly.roots.toFinset.erase (r : ℝ) :=
    Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr hμ⟩
  rw [Finset.prod_eq_zero hmem (by simp), mul_zero]

/-- On a connected `r`-regular graph `G`, `hoffmanPolynomial G r` vanishes at `G.adjEigenvalues i`
for every index `i` with `i.val ≠ 0`. -/
theorem eval_hoffmanPolynomial_adjEigenvalues_of_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) (hi : i.val ≠ 0) :
    (hoffmanPolynomial G r).eval (G.adjEigenvalues i) = 0 := by
  have hmem : G.adjEigenvalues i ∈ (G.adjMatrix ℝ).charpoly.roots := by
    rw [G.roots_charpoly_adjMatrix_real]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  exact eval_hoffmanPolynomial_of_mem_roots_of_ne G hmem
    (adjEigenvalues_lt_of_connected_of_isRegularOfDegree hconn hreg i hi).ne

/-- **Hoffman's theorem**: for a connected `r`-regular graph `G`, evaluating `hoffmanPolynomial G r`
at `G.adjMatrix ℝ` yields the all-ones matrix `allOnesMatrix V`. -/
theorem aeval_hoffmanPolynomial {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree r) :
    Polynomial.aeval (G.adjMatrix ℝ) (hoffmanPolynomial G r) = allOnesMatrix V := by
  have : Nonempty V := hconn.nonempty
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcard).ne'
  let i₀ : Fin (Fintype.card V) := ⟨0, hcard⟩
  have hcount : ((G.adjMatrix ℝ).charpoly).roots.count (r : ℝ) = 1 := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.count_map]
    have hset : Finset.univ.filter
        (fun j : Fin (Fintype.card V) ↦ (r : ℝ) = G.adjEigenvalues j) = {i₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · by_contra hjne
        linarith [adjEigenvalues_lt_of_connected_of_isRegularOfDegree hconn hreg j
          (fun hv ↦ hjne (Fin.ext hv))]
      · rintro rfl
        exact (adjEigenvalues_zero_of_isRegularOfDegree hreg hcard).symm
    rw [show Finset.univ.val.filter
        (fun j : Fin (Fintype.card V) ↦ (r : ℝ) = G.adjEigenvalues j) = {i₀} from
        congrArg Finset.val hset, Multiset.card_singleton]
  have hr_mem : (r : ℝ) ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount]; exact Nat.zero_lt_one
  have hv_ne : allOnesVec V ≠ 0 := fun hz ↦ one_ne_zero (congrFun hz ‹Nonempty V›.some)
  have hproj : G.spectralProj (r : ℝ) = (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
    ext u w
    rw [G.spectralProj_apply_of_count_roots_eq_one hcount hv_ne
      (adjMatrix_mulVec_allOnesVec_of_isRegularOfDegree hreg) u w, dotProduct_allOnesVec_self]
    simp [div_eq_inv_mul]
  rw [G.aeval_eq_sum_eval_smul_spectralProj (hoffmanPolynomial G r),
    Finset.sum_eq_single (r : ℝ)]
  · rw [eval_hoffmanPolynomial_self, hproj, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  · intro θ hθ hne
    rw [eval_hoffmanPolynomial_of_mem_roots_of_ne G (Multiset.mem_toFinset.mp hθ) hne, zero_smul]
  · intro hnot; exact absurd hr_mem hnot

private lemma det_smul_one_add_smul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ).det =
      ∏ i : Fin (Fintype.card V), (a + b * G.adjEigenvalues i) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hmat : a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ =
        (-b) • (Matrix.scalar V (-a / b) - G.adjMatrix ℝ) := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
          G.loopless.irrefl u, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, sub_zero]
        field_simp [hb]
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply_ne _ huv, smul_eq_mul, mul_zero, zero_add,
          zero_sub, mul_neg, neg_mul, neg_neg]
    rw [hmat, Matrix.det_smul, ← Matrix.eval_charpoly, G.charpoly_adjMatrix_real_eq_prod,
      Polynomial.eval_prod]
    have hpow : (-b) ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), (-b) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [hb]; ring

/-- Universal determinant factorization of `a • 1 + b • G.adjMatrix ℝ + c • allOnesMatrix V` for
any `r`-regular graph `G` on a nonempty vertex set (connected or disconnected):
`det (a I + b A(G) + c J) = (a + b r + c |V|) * ∏_{i ≠ 0} (a + b λᵢ(G))`. -/
theorem det_smul_one_add_smul_adjMatrix_add_smul_allOnes [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (a b c : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ + c • allOnesMatrix V).det =
      (a + b * (r : ℝ) + c * (Fintype.card V : ℝ)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          (a + b * G.adjEigenvalues i) := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  let i₀ : Fin (Fintype.card V) := ⟨0, hcard⟩
  let P : ℝ[X] := (-(b • G.adjMatrix ℝ + c • allOnesMatrix V)).charpoly
  let Q : ℝ[X] :=
    (Polynomial.X + Polynomial.C (b * (r : ℝ) + c * (Fintype.card V : ℝ))) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
        (Polynomial.X + Polynomial.C (b * G.adjEigenvalues i))
  have heval_P : ∀ x : ℝ,
      P.eval x = (x • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ + c • allOnesMatrix V).det :=
    fun x ↦ by
      rw [Matrix.eval_charpoly]; congr 1; ext u v
      by_cases huv : u = v <;> simp [huv]
  have heval_Q : ∀ x : ℝ, Q.eval x =
      (x + b * (r : ℝ) + c * (Fintype.card V : ℝ)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          (x + b * G.adjEigenvalues i) := fun x ↦ by simp [Q, Polynomial.eval_prod, add_assoc]
  let B : ℝ := ∑ i : Fin (Fintype.card V), |b * G.adjEigenvalues i|
  have hPQ : P = Q := by
    refine eq_of_forall_gt_eval_eq B fun x hx ↦ ?_
    have hpos_i : ∀ i : Fin (Fintype.card V), 0 < x + b * G.adjEigenvalues i := fun i ↦ by
      have hle : |b * G.adjEigenvalues i| ≤ B :=
        Finset.single_le_sum (f := fun j : Fin (Fintype.card V) ↦ |b * G.adjEigenvalues j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (b * G.adjEigenvalues i)]
    have hdet_pos : 0 < (x • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ).det := by
      rw [det_smul_one_add_smul_adjMatrix]; exact Finset.prod_pos fun i _ ↦ hpos_i i
    let M : Matrix V V ℝ := -(b • G.adjMatrix ℝ)
    have hsub : x • (1 : Matrix V V ℝ) - M = x • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ :=
      sub_neg_eq_add _ _
    have hu : IsUnit (x • (1 : Matrix V V ℝ) - M) := by
      rw [hsub]; exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_pos.ne'.isUnit
    have hrow : M *ᵥ allOnesVec V = (-(b * (r : ℝ))) • allOnesVec V := by
      simp only [M, Matrix.neg_mulVec, Matrix.smul_mulVec,
        adjMatrix_mulVec_allOnesVec_of_isRegularOfDegree hreg, smul_smul, neg_smul]
    have hcor : matrixCoronal M x = (Fintype.card V : ℝ) / (x + b * (r : ℝ)) := by
      simpa [sub_neg_eq_add] using matrixCoronal_of_mulVec_allOnesVec hrow hu
    have hxr_ne : x + b * (r : ℝ) ≠ 0 := by
      have h0 := hpos_i i₀
      rw [adjEigenvalues_zero_of_isRegularOfDegree hreg hcard] at h0; exact h0.ne'
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0) =
        Finset.univ.erase i₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, i₀,
        Fin.ext_iff, and_true]
    have hprod_split : ∏ i : Fin (Fintype.card V), (x + b * G.adjEigenvalues i) =
        (x + b * (r : ℝ)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
            (x + b * G.adjEigenvalues i) := by
      rw [hfilt, ← Finset.mul_prod_erase Finset.univ (fun i ↦ x + b * G.adjEigenvalues i)
        (Finset.mem_univ i₀), adjEigenvalues_zero_of_isRegularOfDegree hreg hcard]
    have hexpr : x • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ + c • allOnesMatrix V =
        x • (1 : Matrix V V ℝ) - M - (-c) • allOnesMatrix V := by
      ext u v
      simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]
      ring
    rw [heval_P, heval_Q, hexpr, det_charmatrix_sub_smul_allOnesMatrix M x (-c) hu, hcor, hsub,
      det_smul_one_add_smul_adjMatrix, hprod_split]
    field_simp [hxr_ne]; ring
  rw [← heval_P, hPQ, heval_Q]

/-- Determinant of `c • 1 - d • allOnesMatrix V` on a nonempty finite index type `V`. -/
theorem det_smul_one_sub_smul_allOnesMatrix [Nonempty V] (c d : ℝ) :
    (c • (1 : Matrix V V ℝ) - d • allOnesMatrix V).det =
      c ^ (Fintype.card V - 1) * (c - (Fintype.card V : ℝ) * d) := by
  have hreg : (⊥ : SimpleGraph V).IsRegularOfDegree 0 := by
    intro v
    rw [← (⊥ : SimpleGraph V).card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w
    simp
  have hdet := det_smul_one_add_smul_adjMatrix_add_smul_allOnes hreg c 0 (-d)
  have hfilt : (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0)).card =
      Fintype.card V - 1 := by
    have hcard : 0 < Fintype.card V := Fintype.card_pos
    have heq : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0) =
        Finset.univ.erase ⟨0, hcard⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp only [zero_smul, add_zero, zero_mul, neg_smul, ← sub_eq_add_neg, Finset.prod_const, hfilt]
    at hdet
  linarith

/-- Universal determinant factorization of `a • 1 + b • G.normLapMatrix + c • allOnesMatrix V` for
any `r`-regular graph `G` on a nonempty vertex set (connected or disconnected):
`det (a I + b ℒ(G) + c J) = (a + c |V|) * ∏_{i ≠ 0} (a + b μ̃ᵢ(G))`. -/
theorem det_smul_one_add_smul_normLapMatrix_add_smul_allOnes [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (a b c : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • G.normLapMatrix + c • allOnesMatrix V).det =
      (a + c * (Fintype.card V : ℝ)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          (a + b * normLapEigenvalues G i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hbot : G = ⊥ := eq_bot_of_isRegularOfDegree_zero hreg
    subst hbot
    have hz0 : (⊥ : SimpleGraph V).isHermitian_normLapMatrix.eigenvalues = 0 :=
      (⊥ : SimpleGraph V).isHermitian_normLapMatrix.eigenvalues_eq_zero_iff.mpr
        SimpleGraph.normLapMatrix_bot
    have hzero_eig : ∀ i : Fin (Fintype.card V),
        normLapEigenvalues (⊥ : SimpleGraph V) i = 0 := fun i ↦ by
      rw [normLapEigenvalues_apply,
        ← (⊥ : SimpleGraph V).isHermitian_normLapMatrix.eigenvalues_apply_equivOfCardEq, hz0]
      rfl
    simp only [SimpleGraph.normLapMatrix_bot, smul_zero, add_zero, hzero_eig, mul_zero]
    simpa using det_smul_one_add_smul_adjMatrix_add_smul_allOnes hreg a 0 c
  · have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    have hmat : a • (1 : Matrix V V ℝ) + b • G.normLapMatrix + c • allOnesMatrix V =
        (a + b) • (1 : Matrix V V ℝ) + (-b / (r : ℝ)) • G.adjMatrix ℝ + c • allOnesMatrix V := by
      rw [normLapMatrix_of_isRegularOfDegree hreg hr]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hr_ne]; ring
    rw [hmat, det_smul_one_add_smul_adjMatrix_add_smul_allOnes hreg (a + b) (-b / (r : ℝ)) c]
    congr 1
    · field_simp [hr_ne]; ring
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [normLapEigenvalues_of_isRegularOfDegree hreg hr i]
      field_simp [hr_ne]; ring

end HoffmanAndRegularDet

end Papers.arxiv_2105_05368
