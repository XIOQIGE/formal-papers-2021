module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10856.Matrices
public import PaperLib.Combinatorics.DistanceSpectrum.TreeLaplacian
public import PaperLib.Combinatorics.SimpleGraph.WeightedLaplacian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moore--Penrose Inverse of Distance Matrices of Weighted Trees

Formalization of Section 5.1 ("Moore--Penrose inverse of the distance matrix of a weighted tree")
from Patricia Mariela Morillas, "Expressions and characterizations for the Moore--Penrose inverse"
(`arXiv:2112.10856`, `main.tex`, lines 1269--1347). All theorems
hold under standard Lean axioms.

## Main declarations

* Weighted tree matrices and invariants (`main.tex:1271-1287`):
  `weightedTreeRecipWeight`, `weightedTreeLap`, `weightedTreeDistMatrix`, `treeTau`,
  `treeTotalWeight`, `treeTotalWeight_eq_sum_sum_div_two`.
* Kurata--Bapat Lemma 9 and kernel characterizations (`main.tex:1297-1298, 1339`):
  `weightedTreeLap_mul_weightedTreeDistMatrix`, `weightedTreeDistMatrix_mul_weightedTreeLap`,
  `weightedTreeLap_ker_eq_span_one`, `weightedTreeDistMatrix_mulVec_treeTau`,
  `ker_weightedTreeDistMatrix_eq_span_treeTau`, `weightedTreeDistMatrix_rank`.
* Rank-1 perturbation formulas and `{1, 3, 4}`-inverse (`main.tex:1300-1326`):
  `isUnit_weightedTreeDistMatrix_add_vecMulVec`, `weightedTreeDistMatrix_pinv_eq_add_inv_sub`
  (`E MPI D wtree 1`), `weightedTreeDistMatrix_pinv_unique_of_mul_eq` (`E MPI D wtree 2`),
  `isOneThreeFourInverse_matrix_weightedTreeDistMatrix_add_inv`,
  `isOneThreeFourInverse_clm_weightedTreeDistMatrix_add_inv` (`C 134 inverse`),
  `weightedTreeDistMatrix_pinv_mulVec_one` (`E MPI D wtree Ddage`),
  `weightedTreeDistMatrix_pinv_mulVec_one_unique`.
* Left projection and kernel actions: `pinv_mul_weightedTreeDistMatrix_eq`,
  `weightedTreeDistMatrix_pinv_mulVec_tau`.

The explicit `D† e` Laplacian formula, Proposition 5.1, repaired Kurata--Bapat Theorem 11, and
the `P_4` counterexamples are formalized in `Papers.arxiv_2112_10856.WeightedTreesLaplacian`.

## Formalization Notes

* Prose at `main.tex:1309-1310` refers to `D + α τ τᵀ` rather than `(D + α τ τᵀ)⁻¹` as a
  `{1, 3, 4}`-inverse of `D` via `C 134 inverse`; here `(D + α τ τᵀ)⁻¹` is proved to be a
  `{1, 3, 4}`-inverse of `D`, while `WeightedTreesLaplacian` proves `D + α τ τᵀ` itself fails
  `{1}`-inversion on `P_4` (`refuted_weightedTree_add_oneInverse`).
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators InnerProduct InnerProductSpace Matrix

section WeightedTreeDefs

variable {V : Type*}

/-- Reciprocal edge weight function equal to `(w i j)⁻¹` on edges of `T` and `0` elsewhere. -/
noncomputable def weightedTreeRecipWeight (T : SimpleGraph V) [DecidableRel T.Adj]
    (w : V → V → ℝ) (i j : V) : ℝ :=
  if T.Adj i j then (w i j)⁻¹ else 0

/-- Unfolded formula for `weightedTreeRecipWeight`. -/
theorem weightedTreeRecipWeight_def (T : SimpleGraph V) [DecidableRel T.Adj] (w : V → V → ℝ) :
    weightedTreeRecipWeight T w = fun i j ↦ if T.Adj i j then (w i j)⁻¹ else 0 := by rfl

/-- Entry formula for `weightedTreeRecipWeight`. -/
@[simp]
theorem weightedTreeRecipWeight_apply (T : SimpleGraph V) [DecidableRel T.Adj] (w : V → V → ℝ)
    (i j : V) :
    weightedTreeRecipWeight T w i j = if T.Adj i j then (w i j)⁻¹ else 0 := by rfl

/-- Symmetry of `weightedTreeRecipWeight` for symmetric edge weights `w`. -/
theorem weightedTreeRecipWeight_symm (T : SimpleGraph V) [DecidableRel T.Adj] {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (i j : V) :
    weightedTreeRecipWeight T w i j = weightedTreeRecipWeight T w j i := by
  simp only [weightedTreeRecipWeight_apply, T.adj_comm, hw_symm j i]

/-- Reciprocal-weight combinatorial Laplacian matrix `L` of a weighted graph `T`. -/
noncomputable def weightedTreeLap [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (w : V → V → ℝ) : Matrix V V ℝ :=
  SimpleGraph.edgeWeightLapMatrix (weightedTreeRecipWeight T w)

/-- Unfolded formula for `weightedTreeLap`. -/
theorem weightedTreeLap_def [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (w : V → V → ℝ) :
    weightedTreeLap T w = SimpleGraph.edgeWeightLapMatrix (weightedTreeRecipWeight T w) := by rfl

/-- Off-diagonal entry of `weightedTreeLap`. -/
theorem weightedTreeLap_apply_of_ne [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    weightedTreeLap T w i j = if T.Adj i j then -(w i j)⁻¹ else 0 := by
  rw [weightedTreeLap_def, SimpleGraph.edgeWeightLapMatrix_apply_of_ne _ hij,
    weightedTreeRecipWeight_apply]
  split_ifs <;> simp

/-- Diagonal entry of `weightedTreeLap`. -/
theorem weightedTreeLap_apply_self [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (w : V → V → ℝ) (i : V) :
    weightedTreeLap T w i i = ∑ k ∈ T.neighborFinset i, (w i k)⁻¹ := by
  classical
  rw [weightedTreeLap_def, SimpleGraph.edgeWeightLapMatrix_apply_self]
  have hsub : T.neighborFinset i ⊆ Finset.univ.erase i := fun k hk ↦
    Finset.mem_erase.mpr ⟨((T.mem_neighborFinset i k).mp hk).ne.symm, Finset.mem_univ k⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [weightedTreeRecipWeight_apply, (T.mem_neighborFinset i k).mp hk]
  · intro k _ hk
    have hnot : ¬ T.Adj i k := fun hadj ↦ hk ((T.mem_neighborFinset i k).mpr hadj)
    simp [weightedTreeRecipWeight_apply, hnot]

/-- Symmetry of `weightedTreeLap` for symmetric edge weights. -/
theorem isSymm_weightedTreeLap [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] {w : V → V → ℝ} (hw_symm : ∀ i j, w i j = w j i) :
    (weightedTreeLap T w).IsSymm :=
  SimpleGraph.isSymm_edgeWeightLapMatrix (weightedTreeRecipWeight_symm T hw_symm)

/-- Hermitian property of `weightedTreeLap` over `ℝ` for symmetric edge weights. -/
theorem weightedTreeLap_isHermitian [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] {w : V → V → ℝ} (hw_symm : ∀ i j, w i j = w j i) :
    (weightedTreeLap T w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_weightedTreeLap T hw_symm

/-- Action of `weightedTreeLap T w` on a vector `x : V → ℝ`. -/
theorem weightedTreeLap_mulVec_apply [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (w : V → V → ℝ) (x : V → ℝ) (i : V) :
    (weightedTreeLap T w *ᵥ x) i = ∑ k ∈ T.neighborFinset i, (w i k)⁻¹ * (x i - x k) := by
  rw [weightedTreeLap_def, SimpleGraph.edgeWeightLapMatrix_mulVec_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (T.neighborFinset i))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [weightedTreeRecipWeight_apply, (T.mem_neighborFinset i k).mp hk]
  · intro k _ hk
    have hnot : ¬ T.Adj i k := fun hadj ↦ hk ((T.mem_neighborFinset i k).mpr hadj)
    simp [weightedTreeRecipWeight_apply, hnot]

/-- The all-ones vector lies in the kernel of `weightedTreeLap T w`. -/
theorem weightedTreeLap_mulVec_one_eq_zero [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (w : V → V → ℝ) :
    weightedTreeLap T w *ᵥ (1 : V → ℝ) = 0 :=
  SimpleGraph.edgeWeightLapMatrix_mulVec_one_eq_zero _

/-- Weighted distance matrix `D` of a tree `T`, whose `(i, j)` entry is the sum of symmetric
weights `w` along the unique `i`-`j` path in `T`. -/
noncomputable def weightedTreeDistMatrix (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ((hT.existsUnique_path i j).choose.edges.map (Sym2.lift ⟨w, hw_symm⟩)).sum

/-- Unfolded formula for `weightedTreeDistMatrix`. -/
theorem weightedTreeDistMatrix_def (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) :
    weightedTreeDistMatrix T hT w hw_symm =
      Matrix.of fun i j ↦
        ((hT.existsUnique_path i j).choose.edges.map (Sym2.lift ⟨w, hw_symm⟩)).sum := by rfl

/-- Entry of `weightedTreeDistMatrix` computed along any simple `i`-`j` path in `T`. -/
theorem weightedTreeDistMatrix_apply_eq_of_isPath (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i) {i j : V} {p : T.Walk i j}
    (hp : p.IsPath) :
    weightedTreeDistMatrix T hT w hw_symm i j = (p.edges.map (Sym2.lift ⟨w, hw_symm⟩)).sum := by
  have hp_eq : p = (hT.existsUnique_path i j).choose :=
    ((hT.existsUnique_path i j).choose_spec.2 p hp)
  rw [weightedTreeDistMatrix_def, Matrix.of_apply, hp_eq]

/-- Diagonal entries of `weightedTreeDistMatrix` vanish. -/
@[simp]
theorem weightedTreeDistMatrix_self (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) (i : V) :
    weightedTreeDistMatrix T hT w hw_symm i i = 0 := by
  rw [weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm SimpleGraph.Walk.IsPath.nil]
  simp

/-- Symmetry of `weightedTreeDistMatrix`. -/
theorem isSymm_weightedTreeDistMatrix (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) :
    (weightedTreeDistMatrix T hT w hw_symm).IsSymm := by
  ext j i
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path i j
  have h1 := weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm hp
  have h2 := weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm hp.reverse
  rw [Matrix.transpose_apply, h1, h2, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    List.sum_reverse]

/-- Hermitian property of `weightedTreeDistMatrix` over `ℝ`. -/
theorem weightedTreeDistMatrix_isHermitian (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) :
    (weightedTreeDistMatrix T hT w hw_symm).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_weightedTreeDistMatrix T hT w hw_symm

/-- Entry of `weightedTreeDistMatrix` along an edge equals the edge weight. -/
@[simp]
theorem weightedTreeDistMatrix_apply_of_adj (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) {i j : V} (hadj : T.Adj i j) :
    weightedTreeDistMatrix T hT w hw_symm i j = w i j := by
  have hp : (SimpleGraph.Walk.cons hadj .nil : T.Walk i j).IsPath :=
    SimpleGraph.Walk.IsPath.nil.cons (by simp [hadj.ne])
  rw [weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm hp]
  simp

/-- Recursive distance identity along a step toward the target in a tree: if `T.Adj i q` and
`T.dist q j + 1 = T.dist i j`, then `D i j = w i q + D q j`. -/
theorem weightedTreeDistMatrix_eq_add_of_dist_add_one (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i) {i q j : V} (hadj : T.Adj i q)
    (hdist : T.dist q j + 1 = T.dist i j) :
    weightedTreeDistMatrix T hT w hw_symm i j =
      w i q + weightedTreeDistMatrix T hT w hw_symm q j := by
  obtain ⟨pqj, hpqj, hlen⟩ := hT.connected.exists_path_of_dist q j
  have hcons_len : (SimpleGraph.Walk.cons hadj pqj).length = T.dist i j := by
    rw [SimpleGraph.Walk.length_cons, hlen, hdist]
  have hcons_path : (SimpleGraph.Walk.cons hadj pqj).IsPath :=
    (SimpleGraph.Walk.cons hadj pqj).isPath_of_length_eq_dist hcons_len
  rw [weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm hcons_path,
    weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm hpqj]
  simp

/-- Degree-defect vector `τ = 2e - δ` with `τ(i) = 2 - deg_T(i)`. -/
def treeTau [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (i : V) : ℝ :=
  2 - (T.degree i : ℝ)

/-- Unfolded formula for `treeTau`. -/
theorem treeTau_def [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    treeTau T = fun i ↦ 2 - (T.degree i : ℝ) := by rfl

/-- Entry formula for `treeTau`. -/
@[simp]
theorem treeTau_apply [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (i : V) :
    treeTau T i = 2 - (T.degree i : ℝ) := by rfl

/-- In any finite tree, `1 ⬝ᵥ treeTau T = 2`. -/
theorem one_dotProduct_treeTau [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    (1 : V → ℝ) ⬝ᵥ treeTau T = 2 := by
  have harb := hT.isArborescent_degree
  rw [SimpleGraph.isArborescent_iff] at harb
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.nonempty
  have hdeg_real : ∑ i : V, (T.degree i : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
    have hnat : (∑ i : V, (T.degree i : ℝ)) = ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast harb
    rw [hnat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpos, Nat.cast_one]
  simp only [dotProduct, Pi.one_apply, one_mul, treeTau_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdeg_real]
  ring

/-- In any finite tree, `treeTau T ⬝ᵥ 1 = 2`. -/
theorem treeTau_dotProduct_one [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    treeTau T ⬝ᵥ (1 : V → ℝ) = 2 := by
  rw [dotProduct_comm, one_dotProduct_treeTau hT]

/-- In any finite tree, `treeTau T` is nonzero. -/
theorem treeTau_ne_zero [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    treeTau T ≠ 0 := by
  intro h0
  have h2 := one_dotProduct_treeTau hT
  rw [h0, dotProduct_zero] at h2
  norm_num at h2

/-- Euclidean norm positivity `0 < ‖WithLp.toLp 2 (treeTau T)‖` for any finite tree. -/
theorem norm_toLp_treeTau_pos [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    0 < ‖WithLp.toLp 2 (treeTau T)‖ :=
  norm_pos_iff.mpr fun h0 ↦ treeTau_ne_zero hT <| funext fun i ↦
    congrArg (fun v : EuclideanSpace ℝ V ↦ v.ofLp i) h0

/-- Identity `τᵀ L τ = δᵀ L δ` since `τ = 2e - δ` and `L e = 0`. -/
theorem treeTau_dotProduct_lap_mulVec_treeTau_eq [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] {w : V → V → ℝ} (hw_symm : ∀ i j, w i j = w j i) :
    treeTau T ⬝ᵥ (weightedTreeLap T w *ᵥ treeTau T) =
      (fun i ↦ (T.degree i : ℝ)) ⬝ᵥ (weightedTreeLap T w *ᵥ fun i ↦ (T.degree i : ℝ)) := by
  let L := weightedTreeLap T w
  let δ : V → ℝ := fun i ↦ (T.degree i : ℝ)
  have hτ : treeTau T = (2 : ℝ) • (1 : V → ℝ) - δ := by
    ext i; simp [δ]
  have hLe : L *ᵥ (1 : V → ℝ) = 0 := weightedTreeLap_mulVec_one_eq_zero T w
  have heL : (1 : V → ℝ) ᵥ* L = 0 := by
    have hsym : Lᵀ = L := isSymm_weightedTreeLap T hw_symm
    rw [← hsym, Matrix.vecMul_transpose, hLe]
  have hLτ : L *ᵥ treeTau T = -(L *ᵥ δ) := by
    rw [hτ, Matrix.mulVec_sub, Matrix.mulVec_smul, hLe, smul_zero, zero_sub]
  change treeTau T ⬝ᵥ (L *ᵥ treeTau T) = δ ⬝ᵥ (L *ᵥ δ)
  rw [hLτ, hτ, sub_dotProduct, smul_dotProduct, dotProduct_neg,
    Matrix.dotProduct_mulVec, heL, zero_dotProduct, neg_zero, smul_zero, zero_sub,
    dotProduct_neg, neg_neg]

/-- Total edge weight `∑_{e ∈ E(T)} w(e)` of a weighted graph `T`. -/
def treeTotalWeight [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) : ℝ :=
  ∑ e ∈ T.edgeFinset, Sym2.lift ⟨w, hw_symm⟩ e

/-- Unfolded formula for `treeTotalWeight`. -/
theorem treeTotalWeight_def [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) :
    treeTotalWeight T w hw_symm = ∑ e ∈ T.edgeFinset, Sym2.lift ⟨w, hw_symm⟩ e := by rfl

/-- Total edge weight equals `(∑ i, ∑ j, w i j) / 2` when `w` vanishes off edges. -/
theorem treeTotalWeight_eq_sum_sum_div_two [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_nonedge : ∀ {i j}, ¬ T.Adj i j → w i j = 0) :
    treeTotalWeight T w hw_symm = (∑ i : V, ∑ j : V, w i j) / 2 := by
  classical
  have hdart_left : ∑ d : T.Dart, w d.fst d.snd = ∑ i : V, ∑ j : V, w i j := by
    have hbij : ∑ d : T.Dart, w d.fst d.snd = ∑ i : V, ∑ j ∈ T.neighborFinset i, w i j := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (fun d _ ↦ Finset.mem_univ d.fst)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_bij (fun d _ ↦ d.snd)
        (fun d hd ↦ (T.mem_neighborFinset i d.snd).mpr
          ((Finset.mem_filter.mp hd).2 ▸ d.adj))
        (fun d₁ hd₁ d₂ hd₂ h ↦ SimpleGraph.Dart.ext _ _ (Prod.ext
          ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) h))
        (fun j hj ↦ ⟨⟨(i, j), (T.mem_neighborFinset i j).mp hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    exact hw_nonedge fun hadj ↦ hj ((T.mem_neighborFinset i j).mpr hadj)
  have hdart_right : ∑ d : T.Dart, w d.fst d.snd = 2 * treeTotalWeight T w hw_symm := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : T.Dart ↦ d.edge)
      (fun d _ ↦ T.mem_edgeFinset.mpr d.edge_mem), treeTotalWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst : ∀ d ∈ Finset.univ.filter (fun d : T.Dart ↦ d.edge = e),
        w d.fst d.snd = Sym2.lift ⟨w, hw_symm⟩ e := fun d hd ↦ by
      rw [← (Finset.mem_filter.mp hd).2]
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      T.dart_edge_fiber_card e (T.mem_edgeFinset.mp he), Nat.cast_ofNat]
  linarith

end WeightedTreeDefs

section LemmaNineAndKernels

variable {V : Type*} [Fintype V]

/-- Left Kurata--Bapat identity for any weighted tree: `L * D = τ 1ᵀ - 2 I`. -/
theorem weightedTreeLap_mul_weightedTreeDistMatrix [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0) :
    weightedTreeLap T w * weightedTreeDistMatrix T hT w hw_symm =
      Matrix.vecMulVec (treeTau T) (fun _ ↦ 1) - (2 : ℝ) • 1 := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  let L := weightedTreeLap T w
  ext j i
  have hentry : (L * D) j i = ∑ k ∈ T.neighborFinset j, (w j k)⁻¹ * (D j i - D k i) := by
    change (L *ᵥ fun k ↦ D k i) j = _
    exact weightedTreeLap_mulVec_apply T w (fun k ↦ D k i) j
  rw [hentry, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    have hDjj : D j j = 0 := weightedTreeDistMatrix_self T hT w hw_symm j
    have hterm : ∑ k ∈ T.neighborFinset j, (w j k)⁻¹ * (D j j - D k j) =
        ∑ _k ∈ T.neighborFinset j, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hadj : T.Adj j k := (T.mem_neighborFinset j k).mp hk
      have hDk : D k j = w j k := by
        change weightedTreeDistMatrix T hT w hw_symm k j = w j k
        rw [weightedTreeDistMatrix_apply_of_adj T hT w hw_symm hadj.symm, hw_symm k j]
      rw [hDjj, hDk, zero_sub, mul_neg, inv_mul_cancel₀ (hw_edge hadj)]
    rw [hterm, Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_neg_one,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, treeTau_apply, mul_one]
    ring
  · obtain ⟨q, ⟨hq_mem, hq_dist, hrest⟩, -⟩ := hT.existsUnique_neighbor_dist_add_one hji
    have hadj_jq : T.Adj j q := (T.mem_neighborFinset j q).mp hq_mem
    have hDq : D j i - D q i = w j q := by
      have hrec := weightedTreeDistMatrix_eq_add_of_dist_add_one T hT w hw_symm hadj_jq hq_dist
      change D j i = w j q + D q i at hrec
      linarith
    have hq_term : (w j q)⁻¹ * (D j i - D q i) = 1 := by
      rw [hDq, inv_mul_cancel₀ (hw_edge hadj_jq)]
    have hsplit : ∑ k ∈ T.neighborFinset j, (w j k)⁻¹ * (D j i - D k i) =
        (w j q)⁻¹ * (D j i - D q i) +
          ∑ k ∈ (T.neighborFinset j).erase q, (w j k)⁻¹ * (D j i - D k i) :=
      (Finset.add_sum_erase (T.neighborFinset j) _ hq_mem).symm
    have hother : ∑ k ∈ (T.neighborFinset j).erase q, (w j k)⁻¹ * (D j i - D k i) =
        ∑ _k ∈ (T.neighborFinset j).erase q, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_erase] at hk
      have hadj_jk : T.Adj j k := (T.mem_neighborFinset j k).mp hk.2
      have hdk : T.dist j i + 1 = T.dist k i := (hrest k hk.2 hk.1).symm
      have hDk : D k i = w j k + D j i := by
        have hrec :=
          weightedTreeDistMatrix_eq_add_of_dist_add_one T hT w hw_symm hadj_jk.symm hdk
        change D k i = w k j + D j i at hrec
        rwa [hw_symm k j] at hrec
      rw [hDk, sub_add_cancel_right, mul_neg, inv_mul_cancel₀ (hw_edge hadj_jk)]
    have hdeg_pos : 1 ≤ T.degree j := by
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨q, hq_mem⟩
    rw [hsplit, hq_term, hother, Finset.sum_const, Finset.card_erase_of_mem hq_mem,
      T.card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_sub hdeg_pos, Nat.cast_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h hji, treeTau_apply, mul_one, mul_zero, sub_zero]
    ring

/-- Right Kurata--Bapat identity for any weighted tree: `D * L = 1 τᵀ - 2 I`. -/
theorem weightedTreeDistMatrix_mul_weightedTreeLap [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0) :
    weightedTreeDistMatrix T hT w hw_symm * weightedTreeLap T w =
      Matrix.vecMulVec (fun _ ↦ 1) (treeTau T) - (2 : ℝ) • 1 := by
  have hL := weightedTreeLap_mul_weightedTreeDistMatrix T hT w hw_symm hw_edge
  have hct := congrArg Matrix.transpose hL
  rw [Matrix.transpose_mul, (isSymm_weightedTreeDistMatrix T hT w hw_symm).eq,
    (isSymm_weightedTreeLap T hw_symm).eq, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one] at hct
  rw [hct]
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- For any weighted tree with nonzero edge weights, `ker L = span {1}`. -/
theorem weightedTreeLap_ker_eq_span_one [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0) :
    LinearMap.ker (weightedTreeLap T w).mulVecLin = Submodule.span ℝ {(1 : V → ℝ)} := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hmul := congrArg (weightedTreeDistMatrix T hT w hw_symm *ᵥ ·) hx
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
      weightedTreeDistMatrix_mul_weightedTreeLap T hT w hw_symm hw_edge, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hx_eq : x = ((treeTau T ⬝ᵥ x) / 2) • (1 : V → ℝ) := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.one_apply] at hi ⊢
      linarith
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact weightedTreeLap_mulVec_one_eq_zero T w

private lemma weightedTreeDistMatrix_mulVec_treeTau_ind (n : ℕ) :
    ∀ (V : Type*) [Fintype V], Fintype.card V = n →
      ∀ (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ)
        (hw_symm : ∀ i j, w i j = w j i),
        (∀ {i j}, T.Adj i j → w i j ≠ 0) →
        weightedTreeDistMatrix T hT w hw_symm *ᵥ treeTau T =
          treeTotalWeight T w hw_symm • (1 : V → ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hn T _ hT w hw_symm hw_edge
    classical
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    have hLDτ : L *ᵥ (D *ᵥ τ) = 0 := by
      have h1τ : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ τ = 2 := one_dotProduct_treeTau hT
      rw [Matrix.mulVec_mulVec,
        weightedTreeLap_mul_weightedTreeDistMatrix T hT w hw_symm hw_edge,
        Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, h1τ,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; simp [τ]
    have hker : D *ᵥ τ ∈ Submodule.span ℝ {(1 : V → ℝ)} := by
      rw [← weightedTreeLap_ker_eq_span_one T hT w hw_symm hw_edge, LinearMap.mem_ker,
        Matrix.mulVecLin_apply]
      exact hLDτ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker
    by_cases hn1 : n ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hn1)
      obtain ⟨p⟩ := hT.nonempty
      have hcard_e : T.edgeFinset.card = 0 := by
        have hce := hT.card_edgeFinset
        omega
      have hw0 : treeTotalWeight T w hw_symm = 0 := by
        rw [treeTotalWeight_def, Finset.card_eq_zero.mp hcard_e, Finset.sum_empty]
      have hc0 : c = 0 := by
        have hp := congrFun hc p
        have hDp : (D *ᵥ τ) p = 0 := by
          simp only [Matrix.mulVec, dotProduct, D]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [Subsingleton.elim x p, weightedTreeDistMatrix_self, zero_mul]
        simpa [← hp, smul_eq_mul] using hDp
      rw [← hc, hc0, hw0]
    · have hn2 : 1 < Fintype.card V := by omega
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
      obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hadj_vp, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
      have hpv : p ≠ v := hadj_vp.ne.symm
      let s : Set V := {v}ᶜ
      let T' : SimpleGraph s := T.induce s
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv_deg, hT.isAcyclic.induce s⟩
      let w' : s → s → ℝ := fun x y ↦ w x.1 y.1
      have hw'_symm : ∀ x y, w' x y = w' y x := fun x y ↦ hw_symm x.1 y.1
      have hw'_edge : ∀ {x y}, T'.Adj x y → w' x y ≠ 0 := fun h ↦ hw_edge h
      have hcard_s : Fintype.card s = Fintype.card V - 1 := by
        simpa [s, Set.mem_compl_iff, Set.mem_singleton_iff] using Set.card_ne_eq v
      have hlt : Fintype.card s < n := by omega
      have hIH := ih (Fintype.card s) hlt s rfl T' hT' w' hw'_symm hw'_edge
      let D' := weightedTreeDistMatrix T' hT' w' hw'_symm
      let τ' := treeTau T'
      let p' : s := ⟨p, hpv⟩
      have hD_eq : ∀ x y : s, D x.1 y.1 = D' x y := fun x y ↦ by
        obtain ⟨q, hq_path, _⟩ := hT'.existsUnique_path x y
        let f : T' →g T := (SimpleGraph.Embedding.induce s).toHom
        have hmap_path : (q.map f).IsPath := hq_path.map Subtype.coe_injective
        dsimp only [D, D']
        change weightedTreeDistMatrix T hT w hw_symm (f x) (f y) =
          weightedTreeDistMatrix T' hT' w' hw'_symm x y
        rw [weightedTreeDistMatrix_apply_eq_of_isPath T hT w hw_symm hmap_path,
          weightedTreeDistMatrix_apply_eq_of_isPath T' hT' w' hw'_symm hq_path,
          SimpleGraph.Walk.edges_map, List.map_map]
        congr 1
        refine List.map_congr_left fun e _ ↦ ?_
        induction e using Sym2.inductionOn with
        | _ a b => rfl
      have hdeg_ne : ∀ x : s, x ≠ p' → T'.degree x = T.degree x.1 := fun x hx ↦ by
        refine SimpleGraph.degree_induce_of_neighborSet_subset (G := T) (s := s) (v := x) ?_
        intro u hu
        change u ≠ v
        rintro rfl
        exact hx (Subtype.ext (hp_uniq x.1 hu.symm))
      have hdeg_p : T'.degree p' + 1 = T.degree p := by
        have hmap : (T'.neighborFinset p').map ⟨Subtype.val, Subtype.coe_injective⟩ =
            (T.neighborFinset p).erase v := by
          ext u
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase,
            SimpleGraph.mem_neighborFinset, Subtype.exists]
          constructor
          · rintro ⟨a, ha, hadj, rfl⟩
            exact ⟨ha, hadj⟩
          · rintro ⟨huv, hadj⟩
            exact ⟨u, huv, hadj, rfl⟩
        have hcard := congrArg Finset.card hmap
        rw [Finset.card_map, T'.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((T.mem_neighborFinset p v).mpr hadj_vp.symm),
          T.card_neighborFinset_eq_degree] at hcard
        have hpos : 1 ≤ T.degree p := by
          rw [← T.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (T.mem_neighborFinset p v).mpr hadj_vp.symm⟩
        omega
      have hτ_rel : ∀ x : s, τ' x = τ x.1 + if x = p' then 1 else 0 := fun x ↦ by
        by_cases hx : x = p'
        · subst hx
          simp only [τ', τ, treeTau_apply, ↓reduceIte]
          have hreal : (T'.degree p' : ℝ) + 1 = (T.degree p : ℝ) := by exact_mod_cast hdeg_p
          change 2 - (T'.degree p' : ℝ) = 2 - (T.degree p : ℝ) + 1
          linarith
        · simp only [τ', τ, treeTau_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
            add_zero, hdeg_ne x hx]
      have hsum_V : (D *ᵥ τ) p = w p v + (D' *ᵥ τ') p' := by
        rw [Matrix.mulVec, dotProduct,
          ← Fintype.sum_subtype_add_sum_subtype (fun y : V ↦ y ∈ s) (fun y ↦ D p y * τ y)]
        have hcomp : (∑ y : {y : V // ¬ y ∈ s}, D p y.1 * τ y.1) = w p v := by
          have heq_v : ∀ y : {y : V // ¬ y ∈ s}, y = ⟨v, by simp [s]⟩ := fun ⟨y, hy⟩ ↦ by
            simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hy
            exact Subtype.ext hy
          rw [Finset.sum_eq_single ⟨v, by simp [s]⟩]
          · dsimp only [D, τ]
            rw [weightedTreeDistMatrix_apply_of_adj T hT w hw_symm hadj_vp.symm,
              treeTau_apply, hv_deg]
            norm_num
          · intro y _ hy
            exact absurd (heq_v y) hy
          · intro hv
            exact absurd (Finset.mem_univ _) hv
        have hs_sum : (∑ x : s, D p x.1 * τ x.1) = (D' *ᵥ τ') p' := by
          rw [Matrix.mulVec, dotProduct]
          have hterm : ∑ x : s, D p x.1 * τ x.1 =
              ∑ x : s, (D' p' x * τ' x - if x = p' then D' p' p' else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hDpx : D p x.1 = D' p' x := hD_eq p' x
            rw [hDpx, hτ_rel x]
            split_ifs with hx
            · subst hx; ring
            · ring
          rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ p') h]
          dsimp only [D']
          rw [weightedTreeDistMatrix_self, sub_zero]
        rw [hcomp, hs_sum, add_comm]
      have hwt_rel : treeTotalWeight T w hw_symm = w p v + treeTotalWeight T' w' hw'_symm := by
        have hmem_e : s(v, p) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadj_vp
        have hmap_e : T'.edgeFinset.map (Function.Embedding.subtype (· ∈ s)).sym2Map =
            T.edgeFinset.erase s(v, p) := by
          have hmf : T'.edgeFinset.map (Function.Embedding.subtype (· ∈ s)).sym2Map =
              T.edgeFinset ∩ s.toFinset.sym2 := by
            dsimp only [T']
            convert SimpleGraph.map_edgeFinset_induce (G := T) (s := s)
          rw [hmf]
          ext e
          simp only [Finset.mem_inter, T.mem_edgeFinset, Finset.mem_sym2_iff, Set.mem_toFinset,
            Finset.mem_erase, ne_eq]
          constructor
          · rintro ⟨he, hs⟩
            refine ⟨fun heq ↦ ?_, he⟩
            have hv_mem : v ∈ e := heq ▸ Sym2.mem_mk_left v p
            exact hs v hv_mem rfl
          · rintro ⟨hne, he⟩
            refine ⟨he, fun u hu hu_v ↦ ?_⟩
            subst hu_v
            induction e using Sym2.inductionOn with
            | _ a b =>
              rw [SimpleGraph.mem_edgeSet] at he
              rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact hne (congrArg (s(u, ·)) (hp_uniq b he))
              · exact hne (Sym2.eq_swap.trans (congrArg (s(u, ·)) (hp_uniq a he.symm)))
        rw [treeTotalWeight_def, ← Finset.add_sum_erase T.edgeFinset _ hmem_e, ← hmap_e,
          Finset.sum_map, treeTotalWeight_def]
        have hvp : Sym2.lift ⟨w, hw_symm⟩ s(v, p) = w p v := hw_symm v p
        rw [hvp]
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.inductionOn with
        | _ a b => rfl
      have hp_val : (D *ᵥ τ) p = treeTotalWeight T w hw_symm := by
        rw [hsum_V, congrFun hIH p', Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hwt_rel]
      have hc_eq : c = treeTotalWeight T w hw_symm := by
        have hp_c := congrFun hc p
        simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hp_c
        exact hp_c.trans hp_val
      rw [← hc, hc_eq]

/-- For any weighted tree with nonzero edge weights, `D *ᵥ τ = (∑_{e ∈ E(T)} w(e)) • 1`. -/
theorem weightedTreeDistMatrix_mulVec_treeTau (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0) :
    weightedTreeDistMatrix T hT w hw_symm *ᵥ treeTau T =
      treeTotalWeight T w hw_symm • (1 : V → ℝ) :=
  weightedTreeDistMatrix_mulVec_treeTau_ind (Fintype.card V) V rfl T hT w hw_symm hw_edge

/-- When the nonzero edge weights sum to `0`, `ker D = span {τ}`. -/
theorem ker_weightedTreeDistMatrix_eq_span_treeTau (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    LinearMap.ker (weightedTreeDistMatrix T hT w hw_symm).mulVecLin =
      Submodule.span ℝ {treeTau T} := by
  classical
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hmul := congrArg (weightedTreeLap T w *ᵥ ·) hx
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
      weightedTreeLap_mul_weightedTreeDistMatrix T hT w hw_symm hw_edge, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hx_eq : x = (((1 : V → ℝ) ⬝ᵥ x) / 2) • treeTau T := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      change ((1 : V → ℝ) ⬝ᵥ x) * treeTau T i - 2 * x i = 0 at hi
      linarith
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      weightedTreeDistMatrix_mulVec_treeTau T hT w hw_symm hw_edge, hw_sum, zero_smul]

/-- Rank of `D` equals `|V| - 1` when the nonzero edge weights sum to `0`. -/
theorem weightedTreeDistMatrix_rank (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    (weightedTreeDistMatrix T hT w hw_symm).rank = Fintype.card V - 1 := by
  have hsum := (weightedTreeDistMatrix T hT w hw_symm).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, ker_weightedTreeDistMatrix_eq_span_treeTau T hT w hw_symm hw_edge hw_sum,
    finrank_span_singleton (treeTau_ne_zero hT), Module.finrank_fintype_fun_eq_card] at hsum
  omega

end LemmaNineAndKernels

section PerturbationFormulas

variable {V : Type*} [Fintype V]

/-- Squared Euclidean norm of `treeTau T` equals `τ ⬝ᵥ τ`. -/
theorem norm_sq_treeTau_eq_dot (T : SimpleGraph V) [DecidableRel T.Adj] :
    ‖WithLp.toLp 2 (treeTau T)‖ ^ 2 = treeTau T ⬝ᵥ treeTau T := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma card_sub_rank_eq_one (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    Fintype.card V - (weightedTreeDistMatrix T hT w hw_symm).rank = 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.nonempty
  rw [weightedTreeDistMatrix_rank T hT w hw_symm hw_edge hw_sum]
  omega

private lemma treeTau_kernel_basis_props (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let f : Fin (Fintype.card V - D.rank) → (V → ℝ) :=
      fun _ ↦ ‖WithLp.toLp 2 (treeTau T)‖⁻¹ • treeTau T
    (∀ k, D *ᵥ f k = 0) ∧ (∀ k, Dᴴ *ᵥ f k = 0) ∧
      (∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0) := by
  intro D f
  have hnτ_pos : 0 < ‖WithLp.toLp 2 (treeTau T)‖ := norm_toLp_treeTau_pos hT
  have hsq : ‖WithLp.toLp 2 (treeTau T)‖ ^ 2 = treeTau T ⬝ᵥ treeTau T := norm_sq_treeTau_eq_dot T
  let e1 : Fin (Fintype.card V - D.rank) ≃ Fin 1 :=
    finCongr (card_sub_rank_eq_one T hT w hw_symm hw_edge hw_sum)
  have hDτ : D *ᵥ treeTau T = 0 := by
    rw [weightedTreeDistMatrix_mulVec_treeTau T hT w hw_symm hw_edge, hw_sum, zero_smul]
  have hf_mem : ∀ k, D *ᵥ f k = 0 := fun _ ↦ by rw [Matrix.mulVec_smul, hDτ, smul_zero]
  have hg_mem : ∀ k, Dᴴ *ᵥ f k = 0 := fun k ↦ by
    rw [(weightedTreeDistMatrix_isHermitian T hT w hw_symm).eq, hf_mem k]
  refine ⟨hf_mem, hg_mem, fun a b ↦ ?_⟩
  have hab : a = b := e1.injective (Subsingleton.elim _ _)
  subst hab
  simp only [ite_true, f, star_trivial, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hsq]
  field_simp [hnτ_pos.ne']

private lemma treeTau_sum_vecMulVec_smul (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) (c : ℝ) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let v : V → ℝ := ‖WithLp.toLp 2 (treeTau T)‖⁻¹ • treeTau T
    ∑ _k : Fin (Fintype.card V - D.rank), c • Matrix.vecMulVec v (star v) =
      (c * (‖WithLp.toLp 2 (treeTau T)‖ ^ 2)⁻¹) •
        Matrix.vecMulVec (treeTau T) (treeTau T) := by
  intro D v
  have hnτ_pos : 0 < ‖WithLp.toLp 2 (treeTau T)‖ := norm_toLp_treeTau_pos hT
  let e1 : Fin (Fintype.card V - D.rank) ≃ Fin 1 :=
    finCongr (card_sub_rank_eq_one T hT w hw_symm hw_edge hw_sum)
  rw [Fintype.sum_equiv e1 _ (fun _ ↦ (c * (‖WithLp.toLp 2 (treeTau T)‖ ^ 2)⁻¹) •
      Matrix.vecMulVec (treeTau T) (treeTau T)) fun _ ↦ ?_]
  · simp
  · ext i j
    simp only [v, star_trivial, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [hnτ_pos.ne']

private lemma weightedTreeDistMatrix_perturbation_pair [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    IsUnit (weightedTreeDistMatrix T hT w hw_symm +
        α • Matrix.vecMulVec (treeTau T) (treeTau T)) ∧
      (weightedTreeDistMatrix T hT w hw_symm).pinv =
        (weightedTreeDistMatrix T hT w hw_symm +
            α • Matrix.vecMulVec (treeTau T) (treeTau T))⁻¹ -
          (α * ‖WithLp.toLp 2 (treeTau T)‖ ^ 4)⁻¹ •
            Matrix.vecMulVec (treeTau T) (treeTau T) := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  let τ := treeTau T
  let nτ : ℝ := ‖WithLp.toLp 2 τ‖
  have hnτ_pos : 0 < nτ := norm_toLp_treeTau_pos hT
  obtain ⟨hf_mem, hg_mem, hf_ortho⟩ :=
    treeTau_kernel_basis_props T hT w hw_symm hw_edge hw_sum
  have hd : ∀ _k : Fin (Fintype.card V - D.rank), α * nτ ^ 2 ≠ 0 :=
    fun _ ↦ mul_ne_zero hα (pow_ne_zero 2 hnτ_pos.ne')
  have hsum1 : ∑ _k : Fin (Fintype.card V - D.rank),
      (α * nτ ^ 2) • Matrix.vecMulVec (nτ⁻¹ • τ) (star (nτ⁻¹ • τ)) =
      α • Matrix.vecMulVec τ τ := by
    have hs := treeTau_sum_vecMulVec_smul T hT w hw_symm hw_edge hw_sum (α * nτ ^ 2)
    have hcoeff : α * nτ ^ 2 * (nτ ^ 2)⁻¹ = α := by field_simp [hnτ_pos.ne']
    dsimp only at hs
    rwa [hcoeff] at hs
  have hsum2 : ∑ _k : Fin (Fintype.card V - D.rank),
      (α * nτ ^ 2)⁻¹ • Matrix.vecMulVec (nτ⁻¹ • τ) (star (nτ⁻¹ • τ)) =
      (α * nτ ^ 4)⁻¹ • Matrix.vecMulVec τ τ := by
    have hs := treeTau_sum_vecMulVec_smul T hT w hw_symm hw_edge hw_sum (α * nτ ^ 2)⁻¹
    have hcoeff : (α * nτ ^ 2)⁻¹ * (nτ ^ 2)⁻¹ = (α * nτ ^ 4)⁻¹ := by
      field_simp [hnτ_pos.ne', hα]
    dsimp only at hs
    rwa [hcoeff] at hs
  have hU := isUnit_add_sum_vecMulVec D (f := fun _ ↦ nτ⁻¹ • τ) hf_mem hf_ortho hg_mem hf_ortho hd
  have hP := pinv_eq_add_sum_vecMulVec_inv_sub D (f := fun _ ↦ nτ⁻¹ • τ) hf_mem hf_ortho hg_mem
    hf_ortho hd
  rw [hsum1] at hU hP
  rw [hsum2] at hP
  exact ⟨hU, hP⟩

/-- Invertibility of `D + α τ τᵀ` for any nonzero `α` when the nonzero edge weights sum to `0`. -/
theorem isUnit_weightedTreeDistMatrix_add_vecMulVec [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    IsUnit (weightedTreeDistMatrix T hT w hw_symm +
      α • Matrix.vecMulVec (treeTau T) (treeTau T)) :=
  (weightedTreeDistMatrix_perturbation_pair T hT w hw_symm hw_edge hw_sum hα).1

/-- Rank-1 perturbation Moore--Penrose inverse formula for a weighted tree:
`D† = (D + α τ τᵀ)⁻¹ - (α ‖τ‖⁴)⁻¹ τ τᵀ`. -/
theorem weightedTreeDistMatrix_pinv_eq_add_inv_sub [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    (weightedTreeDistMatrix T hT w hw_symm).pinv =
      (weightedTreeDistMatrix T hT w hw_symm +
          α • Matrix.vecMulVec (treeTau T) (treeTau T))⁻¹ -
        (α * ‖WithLp.toLp 2 (treeTau T)‖ ^ 4)⁻¹ •
          Matrix.vecMulVec (treeTau T) (treeTau T) :=
  (weightedTreeDistMatrix_perturbation_pair T hT w hw_symm hw_edge hw_sum hα).2

/-- Projection identity `(D + α τ τᵀ) D† = I - ‖τ‖⁻² τ τᵀ`. -/
theorem weightedTreeDistMatrix_add_mul_pinv_eq [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    (weightedTreeDistMatrix T hT w hw_symm + α • Matrix.vecMulVec (treeTau T) (treeTau T)) *
        (weightedTreeDistMatrix T hT w hw_symm).pinv =
      1 - (‖WithLp.toLp 2 (treeTau T)‖ ^ 2)⁻¹ • Matrix.vecMulVec (treeTau T) (treeTau T) := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  let τ := treeTau T
  let M := D + α • Matrix.vecMulVec τ τ
  have hU := isUnit_weightedTreeDistMatrix_add_vecMulVec T hT w hw_symm hw_edge hw_sum hα
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hU
  have hP := weightedTreeDistMatrix_pinv_eq_add_inv_sub T hT w hw_symm hw_edge hw_sum hα
  have hDτ : D *ᵥ τ = 0 := by
    rw [weightedTreeDistMatrix_mulVec_treeTau T hT w hw_symm hw_edge, hw_sum, zero_smul]
  have hDM : M * Matrix.vecMulVec τ τ = (α * ‖WithLp.toLp 2 τ‖ ^ 2) • Matrix.vecMulVec τ τ := by
    dsimp [M]
    rw [Matrix.add_mul, Matrix.mul_vecMulVec, hDτ, Matrix.smul_mul,
      Matrix.vecMulVec_mul_vecMulVec, norm_sq_treeTau_eq_dot T]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hpinv : D.pinv = M⁻¹ - (α * ‖WithLp.toLp 2 τ‖ ^ 4)⁻¹ • Matrix.vecMulVec τ τ := hP
  change M * D.pinv = _
  rw [hpinv, Matrix.mul_sub, M.mul_nonsing_inv hdet, Matrix.mul_smul, hDM, smul_smul]
  have hnτ : ‖WithLp.toLp 2 τ‖ ≠ 0 := (norm_toLp_treeTau_pos hT).ne'
  have hcoeff : (α * ‖WithLp.toLp 2 τ‖ ^ 4)⁻¹ * (α * ‖WithLp.toLp 2 τ‖ ^ 2) =
      (‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ := by
    field_simp [hα, hnτ]
  rw [hcoeff]

/-- Unique matrix equation characterization for `D†`:
`(D + α τ τᵀ) X = I - ‖τ‖⁻² τ τᵀ ↔ X = D†`. -/
theorem weightedTreeDistMatrix_pinv_unique_of_mul_eq [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) (X : Matrix V V ℝ) :
    (weightedTreeDistMatrix T hT w hw_symm + α • Matrix.vecMulVec (treeTau T) (treeTau T)) * X =
        1 - (‖WithLp.toLp 2 (treeTau T)‖ ^ 2)⁻¹ • Matrix.vecMulVec (treeTau T) (treeTau T) ↔
      X = (weightedTreeDistMatrix T hT w hw_symm).pinv := by
  have heq := weightedTreeDistMatrix_add_mul_pinv_eq T hT w hw_symm hw_edge hw_sum hα
  have hU := isUnit_weightedTreeDistMatrix_add_vecMulVec T hT w hw_symm hw_edge hw_sum hα
  have hdet : IsUnit
      (weightedTreeDistMatrix T hT w hw_symm +
        α • Matrix.vecMulVec (treeTau T) (treeTau T)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ heq⟩
  have hm := congrArg
    ((weightedTreeDistMatrix T hT w hw_symm + α • Matrix.vecMulVec (treeTau T) (treeTau T))⁻¹ * ·)
    (hX.trans heq.symm)
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] using hm

/-- `(D + α τ τᵀ)⁻¹` is a `{1, 3, 4}`-inverse of `D` (matrix `IsLeastSquaresInverse` and
`IsMinNormInverse`). -/
theorem isOneThreeFourInverse_matrix_weightedTreeDistMatrix_add_inv [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let G := (D + α • Matrix.vecMulVec (treeTau T) (treeTau T))⁻¹
    D.IsLeastSquaresInverse G ∧ D.IsMinNormInverse G := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  let τ := treeTau T
  let G := (D + α • Matrix.vecMulVec τ τ)⁻¹
  have hP := weightedTreeDistMatrix_pinv_eq_add_inv_sub T hT w hw_symm hw_edge hw_sum hα
  change D.pinv = G - (α * ‖WithLp.toLp 2 τ‖ ^ 4)⁻¹ • Matrix.vecMulVec τ τ at hP
  have hG : G = D.pinv + (α * ‖WithLp.toLp 2 τ‖ ^ 4)⁻¹ • Matrix.vecMulVec τ τ := by
    rw [hP]; abel
  have hDτ : D *ᵥ τ = 0 := by
    rw [weightedTreeDistMatrix_mulVec_treeTau T hT w hw_symm hw_edge, hw_sum, zero_smul]
  have hDr : D * Matrix.vecMulVec τ τ = 0 := by
    rw [Matrix.mul_vecMulVec, hDτ]; ext i j; simp
  have hDl : Matrix.vecMulVec τ τ * D = 0 := by
    have hct := congrArg Matrix.transpose hDr
    rw [Matrix.transpose_mul, (isSymm_weightedTreeDistMatrix T hT w hw_symm).eq,
      Matrix.transpose_zero] at hct
    simpa [Matrix.vecMulVec_apply, mul_comm] using hct
  have hDG : D * G = D * D.pinv := by
    rw [hG, Matrix.mul_add, Matrix.mul_smul, hDr, smul_zero, add_zero]
  have hGD : G * D = D.pinv * D := by
    rw [hG, Matrix.add_mul, Matrix.smul_mul, hDl, smul_zero, add_zero]
  have h1 : D * G * D = D := by rw [hDG, Matrix.mul_pinv_mul_self]
  refine ⟨Matrix.isLeastSquaresInverse_iff.mpr ⟨h1, ?_⟩,
    Matrix.isMinNormInverse_iff.mpr ⟨h1, ?_⟩⟩
  · rw [hDG]; exact Matrix.isHermitian_mul_pinv D
  · rw [hGD]; exact Matrix.isHermitian_pinv_mul D

/-- Operator-theoretic `{1, 3, 4}`-inverse statement on `EuclideanSpace ℝ V`:
`(D + α τ τᵀ)⁻¹` is a `{1, 3, 4}`-inverse of `D`. -/
theorem isOneThreeFourInverse_clm_weightedTreeDistMatrix_add_inv [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let M := D + α • Matrix.vecMulVec (treeTau T) (treeTau T)
    IsOneThreeFourInverse D.toEuclideanLin.toContinuousLinearMap
      M⁻¹.toEuclideanLin.toContinuousLinearMap := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  let τ := treeTau T
  let B := α • Matrix.vecMulVec τ τ
  let M := D + B
  let ops : Bool → EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    fun b ↦ (cond b D B).toEuclideanLin.toContinuousLinearMap
  have hClosed : ∀ b, IsClosed ((ops b).range : Set (EuclideanSpace ℝ V)) :=
    fun _ ↦ Submodule.isClosed_of_finiteDimensional _
  have hDτ : D *ᵥ τ = 0 := by
    rw [weightedTreeDistMatrix_mulVec_treeTau T hT w hw_symm hw_edge, hw_sum, zero_smul]
  have hDB : D * B = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hDτ]; ext i j; simp
  have hBD : B * D = 0 := by
    have hct := congrArg Matrix.transpose hDB
    rw [Matrix.transpose_mul, (isSymm_weightedTreeDistMatrix T hT w hw_symm).eq,
      Matrix.transpose_zero] at hct
    have hBt : Bᵀ = B := by ext i j; simp [B, Matrix.vecMulVec_apply, mul_comm]
    rwa [hBt] at hct
  have hD_adj : (ops true).adjoint = ops true := by
    refine ((ContinuousLinearMap.eq_adjoint_iff (ops true) (ops true)).mpr fun x y ↦ ?_).symm
    change ⟪D.toEuclideanLin x, y⟫_ℝ = ⟪x, D.toEuclideanLin y⟫_ℝ
    have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (weightedTreeDistMatrix_isHermitian T hT w hw_symm)
    exact hs x y
  have hB_adj : (ops false).adjoint = ops false := by
    refine ((ContinuousLinearMap.eq_adjoint_iff (ops false) (ops false)).mpr fun x y ↦ ?_).symm
    change ⟪B.toEuclideanLin x, y⟫_ℝ = ⟪x, B.toEuclideanLin y⟫_ℝ
    have hBh : B.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [B, Matrix.vecMulVec_apply, mul_comm]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hBh) x y
  have hmul0 : ∀ k k', k ≠ k' → (cond k D B) * (cond k' D B) = 0 := fun k k' hk ↦ by
    cases k <;> cases k' <;> first | exact absurd rfl hk | exact hDB | exact hBD
  have hRange : ∀ k k', k ≠ k' → (ops k).range ≤ (ops k').adjoint.ker := by
    rintro k k' hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hadj : (ops k').adjoint = ops k' := by cases k' <;> [exact hB_adj; exact hD_adj]
    rw [hadj]
    change (cond k' D B).toEuclideanLin ((cond k D B).toEuclideanLin x) = 0
    have hcomp : (cond k' D B).toEuclideanLin ((cond k D B).toEuclideanLin x) =
        ((cond k' D B) * (cond k D B)).toEuclideanLin x := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hmul0 k' k hk.symm, Matrix.toEuclideanLin.map_zero, LinearMap.zero_apply]
  have hRangeAdj : ∀ k k', k ≠ k' → (ops k).adjoint.range ≤ (ops k').ker := by
    intro k k' hk
    have hadj : (ops k).adjoint = ops k := by cases k <;> [exact hB_adj; exact hD_adj]
    have hadj' : (ops k').adjoint = ops k' := by cases k' <;> [exact hB_adj; exact hD_adj]
    rw [hadj, ← hadj']
    exact hRange k k' hk
  have hSumEq : ∑ b : Bool, ops b = M.toEuclideanLin.toContinuousLinearMap := by
    rw [Fintype.sum_bool]
    ext x i
    simp [ops, M, Matrix.toLpLin_apply]
  have hSumClosed : IsClosed ((∑ b : Bool, ops b).range : Set (EuclideanSpace ℝ V)) :=
    Submodule.isClosed_of_finiteDimensional _
  have h134 := isOneThreeFourInverse_moorePenrose_sum ops hClosed hRange hRangeAdj hSumClosed true
  have hU := isUnit_weightedTreeDistMatrix_add_vecMulVec T hT w hw_symm hw_edge hw_sum hα
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hU
  have hinv_clm : (∑ b : Bool, ops b).moorePenrose hSumClosed =
      M⁻¹.toEuclideanLin.toContinuousLinearMap := by
    symm
    rw [← ContinuousLinearMap.eq_moorePenrose_iff_isMoorePenroseInverse, hSumEq]
    change LinearMap.IsMoorePenroseInverse M.toEuclideanLin M⁻¹.toEuclideanLin
    exact LinearMap.IsMoorePenroseInverse.of_comp_eq_id
      (by rw [← Matrix.toLpLin_mul_same, M.nonsing_inv_mul hdet, Matrix.toLpLin_one])
      (by rw [← Matrix.toLpLin_mul_same, M.mul_nonsing_inv hdet, Matrix.toLpLin_one])
  rwa [hinv_clm] at h134

/-- Explicit formula for `D† e`:
`D† e = (D + α τ τᵀ)⁻¹ e - (2 / (α ‖τ‖⁴)) τ`. -/
theorem weightedTreeDistMatrix_pinv_mulVec_one [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) :
    (weightedTreeDistMatrix T hT w hw_symm).pinv *ᵥ (1 : V → ℝ) =
      (weightedTreeDistMatrix T hT w hw_symm +
          α • Matrix.vecMulVec (treeTau T) (treeTau T))⁻¹ *ᵥ (1 : V → ℝ) -
        (2 / (α * ‖WithLp.toLp 2 (treeTau T)‖ ^ 4)) • treeTau T := by
  have hP := weightedTreeDistMatrix_pinv_eq_add_inv_sub T hT w hw_symm hw_edge hw_sum hα
  have hmul := congrArg (· *ᵥ (1 : V → ℝ)) hP
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    treeTau_dotProduct_one hT, smul_smul] at hmul
  simpa [div_eq_mul_inv, mul_comm] using hmul

/-- Unique linear system characterizing `D† e`:
`(D + α τ τᵀ) x = e - (2 / ‖τ‖²) τ ↔ x = D† e`. -/
theorem weightedTreeDistMatrix_pinv_mulVec_one_unique (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) {α : ℝ} (hα : α ≠ 0) (x : V → ℝ) :
    (weightedTreeDistMatrix T hT w hw_symm + α • Matrix.vecMulVec (treeTau T) (treeTau T)) *ᵥ x =
        (1 : V → ℝ) - (2 / ‖WithLp.toLp 2 (treeTau T)‖ ^ 2) • treeTau T ↔
      x = (weightedTreeDistMatrix T hT w hw_symm).pinv *ᵥ (1 : V → ℝ) := by
  classical
  have heq := weightedTreeDistMatrix_add_mul_pinv_eq T hT w hw_symm hw_edge hw_sum hα
  have heq_vec :
      (weightedTreeDistMatrix T hT w hw_symm + α • Matrix.vecMulVec (treeTau T) (treeTau T)) *ᵥ
          ((weightedTreeDistMatrix T hT w hw_symm).pinv *ᵥ (1 : V → ℝ)) =
        (1 : V → ℝ) - (2 / ‖WithLp.toLp 2 (treeTau T)‖ ^ 2) • treeTau T := by
    rw [Matrix.mulVec_mulVec, heq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, treeTau_dotProduct_one hT, smul_smul]
    simp [div_eq_mul_inv, mul_comm]
  have hU := isUnit_weightedTreeDistMatrix_add_vecMulVec T hT w hw_symm hw_edge hw_sum hα
  have hdet : IsUnit
      (weightedTreeDistMatrix T hT w hw_symm +
        α • Matrix.vecMulVec (treeTau T) (treeTau T)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ heq_vec⟩
  have hm := congrArg
    ((weightedTreeDistMatrix T hT w hw_symm +
      α • Matrix.vecMulVec (treeTau T) (treeTau T))⁻¹ *ᵥ ·)
    (hx.trans heq_vec.symm)
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul, Matrix.one_mulVec] using hm

/-- Left product `D† D = I - ‖τ‖⁻² τ τᵀ` when nonzero edge weights sum to `0`. -/
theorem pinv_mul_weightedTreeDistMatrix_eq [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    (weightedTreeDistMatrix T hT w hw_symm).pinv * weightedTreeDistMatrix T hT w hw_symm =
      1 - (‖WithLp.toLp 2 (treeTau T)‖ ^ 2)⁻¹ • Matrix.vecMulVec (treeTau T) (treeTau T) := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  let v : V → ℝ := ‖WithLp.toLp 2 (treeTau T)‖⁻¹ • treeTau T
  obtain ⟨hf_mem, -, hf_ortho⟩ :=
    treeTau_kernel_basis_props T hT w hw_symm hw_edge hw_sum
  have hproj := sum_vecMulVec_star_eq_one_sub_pinv_mul D (f := fun _ ↦ v) hf_mem hf_ortho
  have hsum := treeTau_sum_vecMulVec_smul T hT w hw_symm hw_edge hw_sum 1
  dsimp only at hsum
  simp only [one_smul, one_mul] at hsum
  rw [hsum] at hproj
  calc D.pinv * D = 1 - (1 - D.pinv * D) := (sub_sub_cancel 1 (D.pinv * D)).symm
    _ = 1 - (‖WithLp.toLp 2 (treeTau T)‖ ^ 2)⁻¹ •
          Matrix.vecMulVec (treeTau T) (treeTau T) := by rw [← hproj]

/-- Kernel action `D† τ = 0` when nonzero edge weights sum to `0`. -/
theorem weightedTreeDistMatrix_pinv_mulVec_tau (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    (weightedTreeDistMatrix T hT w hw_symm).pinv *ᵥ treeTau T = 0 := by
  let D := weightedTreeDistMatrix T hT w hw_symm
  have hker : treeTau T ∈ LinearMap.ker D.pinv.mulVecLin := by
    rw [Matrix.ker_mulVecLin_pinv,
      (weightedTreeDistMatrix_isHermitian T hT w hw_symm).eq,
      ker_weightedTreeDistMatrix_eq_span_treeTau T hT w hw_symm hw_edge hw_sum]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact LinearMap.mem_ker.mp hker

end PerturbationFormulas

end Papers.arxiv_2112_10856
