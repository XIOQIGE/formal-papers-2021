module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Schwartz-Zippel
   Type Estimate for Homogenous Finite Field Polynomials", arXiv:2112.05618v1,
   https://arxiv.org/abs/2112.05618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdmondsMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2112_05618.ZeroBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Randomized Perfect Matching Testing via Homogeneous Edmonds Determinants

Formalization of Section 3 ("Perfect matching") of `arXiv:2112.05618v1`, proved under standard
Lean axioms. For a balanced bipartite graph `G : SimpleGraph (ι ⊕ ι)` with parts
`Set.range Sum.inl` and `Set.range Sum.inr` of cardinality `k = Fintype.card ι`, we connect
`SimpleGraph.Subgraph.IsPerfectMatching` and `SimpleGraph.IsMatchingFree` to the symbolic Edmonds
determinant, prove multilinear homogeneity of degree `k`, and establish the single-trial and
`n`-trial error bounds over finite fields of size `q ≥ k + 1` and over `ZMod 2`.

## Source correspondence

* `ICMC_134_AAM_template.tex`, `\label{examples}`, `\label{a_entry}`:
  `exists_isPerfectMatching_iff_exists_perm`,
  `det_edmondsMatrix_ne_zero_iff_exists_isPerfectMatching`,
  `det_edmondsMatrix_eq_zero_iff_isMatchingFree`,
  `bipartiteEdgeEdmondsMatrix`, `det_bipartiteEdgeEdmondsMatrix_eq_zero_iff_isMatchingFree`,
  `isMultilinearHomogeneous_det_edmondsMatrix`,
  `isMultilinearHomogeneous_det_bipartiteEdgeEdmondsMatrix`, `edmondsEvalMatrix`,
  `edmondsSingleDecision`, `edmondsTrialsDecision`, `edmondsSingleWrongProb_le_schwartz_zippel`,
  `edmondsTrialsWrongProb_le_schwartz_zippel`, `uniformFintype_zmod2_probs`,
  `edmondsSingleWrongProb_zmod2_le`, `edmondsTrialsWrongProb_zmod2_le`.
-/

public section

namespace Papers.arxiv_2112_05618

open scoped ENNReal

/-! ### Balanced bipartite matchings and the Edmonds matrix criterion -/

/-- Any cross-part permutation transversal `σ : Equiv.Perm ι` on `G : SimpleGraph (ι ⊕ ι)` yields
a spanning perfect matching subgraph of `G`. -/
theorem exists_isPerfectMatching_of_exists_perm {ι : Type*} {G : SimpleGraph (ι ⊕ ι)}
    (h : ∃ σ : Equiv.Perm ι, ∀ i : ι, G.Adj (Sum.inl i) (Sum.inr (σ i))) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨{
    verts := Set.univ
    Adj := fun u v ↦ (∃ i, u = Sum.inl i ∧ v = Sum.inr (σ i)) ∨
      (∃ i, u = Sum.inr (σ i) ∧ v = Sum.inl i)
    adj_sub := by
      rintro u v (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact hσ i
      · exact (hσ i).symm
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨by
      rintro u v (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact Or.inr ⟨i, rfl, rfl⟩
      · exact Or.inl ⟨i, rfl, rfl⟩⟩ }, ?_⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  rintro (i | j)
  · refine ⟨Sum.inr (σ i), Or.inl ⟨i, rfl, rfl⟩, ?_⟩
    rintro w (⟨i', hi', rfl⟩ | ⟨i', hi', _⟩)
    · cases hi'; rfl
    · cases hi'
  · refine ⟨Sum.inl (σ.symm j), Or.inr ⟨σ.symm j, by simp, rfl⟩, ?_⟩
    rintro w (⟨i', hi', _⟩ | ⟨i', hi', rfl⟩)
    · cases hi'
    · cases hi'; simp

/-- On a balanced bipartite graph `G : SimpleGraph (ι ⊕ ι)`, `G` admits a perfect matching iff it
admits a cross-part permutation transversal `σ : Equiv.Perm ι`. -/
theorem exists_isPerfectMatching_iff_exists_perm {ι : Type*} {G : SimpleGraph (ι ⊕ ι)}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∃ σ : Equiv.Perm ι, ∀ i : ι, G.Adj (Sum.inl i) (Sum.inr (σ i)) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, exists_isPerfectMatching_of_exists_perm⟩
  have huniq := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  have hL : ∀ i : ι, ∃ j : ι, M.Adj (Sum.inl i) (Sum.inr j) := fun i ↦ by
    obtain ⟨w, hw, _⟩ := huniq (Sum.inl i)
    obtain ⟨j, rfl⟩ := hBip.mem_of_mem_adj ⟨i, rfl⟩ (M.adj_sub hw); exact ⟨j, hw⟩
  have hR : ∀ j : ι, ∃ i : ι, M.Adj (Sum.inl i) (Sum.inr j) := fun j ↦ by
    obtain ⟨u, hu, _⟩ := huniq (Sum.inr j)
    obtain ⟨i, rfl⟩ := hBip.mem_of_mem_adj' ⟨j, rfl⟩ (M.adj_sub hu.symm); exact ⟨i, hu.symm⟩
  choose f hf using hL; choose g hg using hR
  exact ⟨⟨f, g, fun i ↦ Sum.inl.inj (hM.1.eq_of_adj_right (hg (f i)) (hf i)),
    fun j ↦ Sum.inr.inj (hM.1.eq_of_adj_left (hf (g j)) (hg j))⟩, fun i ↦ M.adj_sub (hf i)⟩

lemma isMatchingFree_iff_not_exists_isPerfectMatching {V : Type*} {G : SimpleGraph V} :
    G.IsMatchingFree ↔ ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := not_exists.symm

lemma not_isMatchingFree_iff_exists_isPerfectMatching {V : Type*} {G : SimpleGraph V} :
    ¬ G.IsMatchingFree ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical rw [isMatchingFree_iff_not_exists_isPerfectMatching, not_not]

/-- Edge-indexed Edmonds matrix `A = [a_{u,v}]` over variables `{x_{u,v} : (u,v) ∈ E}`. -/
noncomputable def bipartiteEdgeEdmondsMatrix (R : Type*) [CommSemiring R] {ι : Type*}
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    Matrix ι ι (MvPolynomial {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} R) :=
  Matrix.of fun i j ↦
    if h : G.Adj (Sum.inl i) (Sum.inr j) then MvPolynomial.X ⟨(i, j), h⟩ else 0

lemma bipartiteEdgeEdmondsMatrix_def (R : Type*) [CommSemiring R] {ι : Type*}
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    bipartiteEdgeEdmondsMatrix R G = Matrix.of fun i j ↦
      if h : G.Adj (Sum.inl i) (Sum.inr j) then MvPolynomial.X ⟨(i, j), h⟩ else 0 := by rfl

@[simp]
lemma bipartiteEdgeEdmondsMatrix_apply (R : Type*) [CommSemiring R] {ι : Type*}
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (i j : ι) :
    bipartiteEdgeEdmondsMatrix R G i j =
      if h : G.Adj (Sum.inl i) (Sum.inr j) then MvPolynomial.X ⟨(i, j), h⟩ else 0 := by rfl

/-- Renaming edge variables into `ι × ι` carries `bipartiteEdgeEdmondsMatrix R G` to
`G.edmondsMatrix R`. -/
theorem map_rename_bipartiteEdgeEdmondsMatrix (R : Type*) [CommSemiring R] {ι : Type*}
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    (bipartiteEdgeEdmondsMatrix R G).map (MvPolynomial.rename Subtype.val) =
      G.edmondsMatrix R := by
  ext i j; by_cases h : G.Adj (Sum.inl i) (Sum.inr j) <;> simp [h]

/-- Renaming edge variables into `ι × ι` carries `(bipartiteEdgeEdmondsMatrix R G).det` to
`(G.edmondsMatrix R).det`. -/
theorem rename_det_bipartiteEdgeEdmondsMatrix (R : Type*) [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    MvPolynomial.rename Subtype.val (bipartiteEdgeEdmondsMatrix R G).det =
      (G.edmondsMatrix R).det := by
  rw [← map_rename_bipartiteEdgeEdmondsMatrix R G, ← AlgHom.coe_toRingHom, RingHom.map_det]; rfl

section EdmondsCriterion

variable (R : Type*) [CommRing R] [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph (ι ⊕ ι)} [DecidableRel G.Adj]

/-- Over a nontrivial commutative ring, `(G.edmondsMatrix R).det ≠ 0` iff `G` has a perfect
matching. -/
theorem det_edmondsMatrix_ne_zero_iff_exists_isPerfectMatching
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (G.edmondsMatrix R).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [SimpleGraph.det_edmondsMatrix_ne_zero_iff, exists_isPerfectMatching_iff_exists_perm hBip]

/-- Over a nontrivial commutative ring, `(G.edmondsMatrix R).det = 0` iff `G.IsMatchingFree`. -/
theorem det_edmondsMatrix_eq_zero_iff_isMatchingFree
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (G.edmondsMatrix R).det = 0 ↔ G.IsMatchingFree := by
  classical
  rw [isMatchingFree_iff_not_exists_isPerfectMatching,
    ← det_edmondsMatrix_ne_zero_iff_exists_isPerfectMatching R hBip, not_not]

/-- Nonvanishing of `(bipartiteEdgeEdmondsMatrix R G).det` characterizes existence of a perfect
matching. -/
theorem det_bipartiteEdgeEdmondsMatrix_ne_zero_iff_exists_isPerfectMatching
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (bipartiteEdgeEdmondsMatrix R G).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have hf : Function.Injective
      (Subtype.val : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → ι × ι) :=
    Subtype.val_injective
  have hzero : (bipartiteEdgeEdmondsMatrix R G).det = 0 ↔ (G.edmondsMatrix R).det = 0 := by
    rw [← rename_det_bipartiteEdgeEdmondsMatrix R G]
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    simpa [h] using
      (MvPolynomial.killCompl_rename_app hf (bipartiteEdgeEdmondsMatrix R G).det).symm
  rw [Ne, hzero, ← Ne, det_edmondsMatrix_ne_zero_iff_exists_isPerfectMatching R hBip]

/-- Vanishing of `(bipartiteEdgeEdmondsMatrix R G).det` characterizes `G.IsMatchingFree`. -/
theorem det_bipartiteEdgeEdmondsMatrix_eq_zero_iff_isMatchingFree
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (bipartiteEdgeEdmondsMatrix R G).det = 0 ↔ G.IsMatchingFree := by
  classical
  rw [isMatchingFree_iff_not_exists_isPerfectMatching,
    ← det_bipartiteEdgeEdmondsMatrix_ne_zero_iff_exists_isPerfectMatching R hBip, not_not]

end EdmondsCriterion

private lemma map_subtype_restrict_iidUniformPMF {α F : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] [Fintype F] [Nonempty F] :
    (iidUniformPMF α F).map (fun ω : α → F ↦ ω ∘ Subtype.val) =
      iidUniformPMF {a : α // p a} F := by
  classical
  ext ω₀; rw [PMF.map_apply, tsum_fintype, iidUniformPMF_apply]
  let e : (α → F) ≃ ({a : α // p a} → F) × ({a : α // ¬ p a} → F) :=
    Equiv.piEquivPiSubtypeProd p (fun _ ↦ F)
  rw [← Equiv.sum_comp e.symm]
  have hcond : ∀ x : ({a : α // p a} → F) × ({a : α // ¬ p a} → F),
      (ω₀ = (e.symm x) ∘ Subtype.val) ↔ x.1 = ω₀ := by
    rintro ⟨x₁, x₂⟩
    have hev : (e.symm (x₁, x₂)) ∘ Subtype.val = x₁ := by ext a; simp [e, a.2]
    rw [hev, eq_comm]
  simp_rw [iidUniformPMF_apply, hcond, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω₀]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_pi, Finset.prod_const]
    have hcard : Fintype.card α =
        Fintype.card {a : α // p a} + Fintype.card {a : α // ¬ p a} :=
      (Fintype.card_congr (Equiv.sumCompl p)).symm.trans Fintype.card_sum
    have hq0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hqtop : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcancel : (Fintype.card F : ℝ≥0∞) ^ Fintype.card {a : α // ¬ p a} *
        ((Fintype.card F : ℝ≥0∞)⁻¹) ^ Fintype.card {a : α // ¬ p a} = 1 := by
      rw [← ENNReal.inv_pow]
      exact ENNReal.mul_inv_cancel (pow_ne_zero _ hq0) (ENNReal.pow_ne_top hqtop)
    rw [Nat.cast_pow, hcard, pow_add, ← mul_assoc, mul_right_comm, hcancel, one_mul]
  · intro x₁ _ hx₁; simp [hx₁]
  · intro hmem; exact absurd (Finset.mem_univ ω₀) hmem

/-- Under `iidUniformPMF`, evaluating `(bipartiteEdgeEdmondsMatrix F G).det` has the same `PMF`
distribution as evaluating `(G.edmondsMatrix F).det`. -/
theorem map_eval_det_bipartiteEdgeEdmondsMatrix_iidUniformPMF {ι F : Type*} [CommRing F]
    [Fintype F] [Fintype ι] [DecidableEq ι] (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} F).map
        (fun ω ↦ MvPolynomial.eval ω (bipartiteEdgeEdmondsMatrix F G).det) =
      (iidUniformPMF (ι × ι) F).map (fun ω ↦ MvPolynomial.eval ω (G.edmondsMatrix F).det) := by
  rw [← map_subtype_restrict_iidUniformPMF (fun e : ι × ι ↦ G.Adj (Sum.inl e.1) (Sum.inr e.2)),
    PMF.map_comp]
  congr 1; ext ω
  simp [Function.comp_apply, ← rename_det_bipartiteEdgeEdmondsMatrix F G,
    MvPolynomial.eval_rename]

private lemma zeroProb_eq_map_eval_zero {σ F : Type*} [Fintype σ] [Field F] [Fintype F]
    (Q : MvPolynomial σ F) :
    zeroProb Q = (((iidUniformPMF σ F).map (fun ω ↦ MvPolynomial.eval ω Q)) 0).toReal := by
  classical
  rw [zeroProb_def, eventProb_def, PMF.toOuterMeasure_apply_fintype, PMF.map_apply, tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : MvPolynomial.eval ω Q = 0
  · simp [mem_zeroSet_iff, hω]
  · simp [mem_zeroSet_iff, hω, Ne.symm hω]

/-- The zero probability of `(bipartiteEdgeEdmondsMatrix F G).det` over edge variables coincides
with the zero probability of `(G.edmondsMatrix F).det` over `ι × ι` variables. -/
theorem zeroProb_det_bipartiteEdgeEdmondsMatrix_eq {ι F : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    zeroProb (bipartiteEdgeEdmondsMatrix F G).det = zeroProb (G.edmondsMatrix F).det := by
  rw [zeroProb_eq_map_eval_zero, zeroProb_eq_map_eval_zero]
  exact congrArg (fun μ : PMF F ↦ (μ 0).toReal)
    (map_eval_det_bipartiteEdgeEdmondsMatrix_iidUniformPMF (F := F) G)

/-! ### Multilinear homogeneity of the Edmonds determinant -/

private lemma isHomogeneous_det_of_entries {σ R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ R)) (hA : ∀ i j, (A i j).IsHomogeneous 1) :
    A.det.IsHomogeneous (Fintype.card ι) := by
  rw [Matrix.det_apply']; simp_rw [← zsmul_eq_mul]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ (Fintype.card ι) fun σ _ ↦ ?_
  have hprod : (∏ i : ι, A (σ i) i).IsHomogeneous (Fintype.card ι) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i ↦ A (σ i) i) (fun _ ↦ 1) (fun i _ ↦ hA (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simpa [h1] using hprod
  · simpa [h1] using hprod.neg

private lemma degreeOf_prod_le_sum {σ R : Type*} [CommRing R] {ι : Type*} (v : σ)
    (f : ι → MvPolynomial σ R) (s : Finset ι) :
    (∏ i ∈ s, f i).degreeOf v ≤ ∑ i ∈ s, (f i).degreeOf v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le v (f a) (∏ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma degreeOf_sum_le_of_forall {σ R : Type*} [CommRing R] {α : Type*} (v : σ)
    (f : α → MvPolynomial σ R) {d : ℕ} (s : Finset α) (hf : ∀ a ∈ s, (f a).degreeOf v ≤ d) :
    (∑ a ∈ s, f a).degreeOf v ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_add_le v (f a) (∑ x ∈ s, f x)).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))))

private lemma degreeOf_neg_eq {σ R : Type*} [CommRing R] (v : σ) (P : MvPolynomial σ R) :
    (-P).degreeOf v = P.degreeOf v := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  congr 1; ext m; simp [MvPolynomial.mem_support_iff]

private lemma degreeOf_det_edmondsMatrix_le_one (R : Type*) [CommRing R] [Nontrivial R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj]
    (p : ι × ι) : (G.edmondsMatrix R).det.degreeOf p ≤ 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp_rw [← zsmul_eq_mul, Matrix.transpose_apply]
  refine degreeOf_sum_le_of_forall p _ Finset.univ fun σ _ ↦ ?_
  have hprod : (∏ i : ι, G.edmondsMatrix R i (σ i)).degreeOf p ≤ 1 := by
    refine (degreeOf_prod_le_sum p (fun i ↦ G.edmondsMatrix R i (σ i)) Finset.univ).trans ?_
    have hbound : ∀ i : ι,
        (G.edmondsMatrix R i (σ i)).degreeOf p ≤ if i = p.1 then 1 else 0 := fun i ↦ by
      rw [SimpleGraph.edmondsMatrix_apply]
      split_ifs with hadj hi
      · rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
      · have hne : p ≠ (i, σ i) := fun h ↦ hi (congrArg Prod.fst h).symm
        rw [MvPolynomial.degreeOf_X]
        split_ifs with hp
        · exact absurd hp hne
        · exact le_rfl
      · simp
      · simp
    exact (Finset.sum_le_sum fun i _ ↦ hbound i).trans (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simpa [h1] using hprod
  · simpa [h1, degreeOf_neg_eq] using hprod

/-- When a balanced bipartite graph `G : SimpleGraph (ι ⊕ ι)` admits a perfect matching, its
Edmonds determinant `(G.edmondsMatrix R).det` is multilinear homogeneous of degree
`Fintype.card ι`. -/
theorem isMultilinearHomogeneous_det_edmondsMatrix (R : Type*) [CommRing R] [Nontrivial R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGraph (ι ⊕ ι)} [DecidableRel G.Adj]
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    IsMultilinearHomogeneous (Fintype.card ι) (G.edmondsMatrix R).det := by
  rw [isMultilinearHomogeneous_iff]
  refine ⟨(det_edmondsMatrix_ne_zero_iff_exists_isPerfectMatching R hBip).mpr hM,
    isHomogeneous_det_of_entries (G.edmondsMatrix R) fun i j ↦ ?_,
    degreeOf_det_edmondsMatrix_le_one R G⟩
  rw [SimpleGraph.edmondsMatrix_apply]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X R (i, j)
  · exact MvPolynomial.isHomogeneous_zero (ι × ι) R 1

/-- When a balanced bipartite graph `G : SimpleGraph (ι ⊕ ι)` admits a perfect matching, its
edge-indexed Edmonds determinant `(bipartiteEdgeEdmondsMatrix R G).det` is multilinear homogeneous
of degree `Fintype.card ι`. -/
theorem isMultilinearHomogeneous_det_bipartiteEdgeEdmondsMatrix (R : Type*) [CommRing R]
    [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι] {G : SimpleGraph (ι ⊕ ι)}
    [DecidableRel G.Adj] (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    IsMultilinearHomogeneous (Fintype.card ι) (bipartiteEdgeEdmondsMatrix R G).det := by
  rw [isMultilinearHomogeneous_iff]
  refine ⟨(det_bipartiteEdgeEdmondsMatrix_ne_zero_iff_exists_isPerfectMatching R hBip).mpr hM,
    isHomogeneous_det_of_entries (bipartiteEdgeEdmondsMatrix R G) fun i j ↦ ?_, fun e ↦ ?_⟩
  · rw [bipartiteEdgeEdmondsMatrix_apply]
    split_ifs with h
    · exact MvPolynomial.isHomogeneous_X R
        (⟨(i, j), h⟩ : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)})
    · exact MvPolynomial.isHomogeneous_zero
        {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} R 1
  · have hf : Function.Injective
        (Subtype.val : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → ι × ι) :=
      Subtype.val_injective
    have hdeg := MvPolynomial.degreeOf_rename_of_injective
      (p := (bipartiteEdgeEdmondsMatrix R G).det) hf e
    rw [rename_det_bipartiteEdgeEdmondsMatrix R G] at hdeg
    rw [← hdeg]
    exact degreeOf_det_edmondsMatrix_le_one R G e.val

/-! ### Randomized perfect matching decision procedures and error bounds -/

/-- Evaluation of the edge-indexed Edmonds matrix at an edge assignment `ω`. -/
noncomputable def edmondsEvalMatrix {ι R : Type*} [CommSemiring R] (G : SimpleGraph (ι ⊕ ι))
    [DecidableRel G.Adj] (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) :
    Matrix ι ι R :=
  (bipartiteEdgeEdmondsMatrix R G).map (MvPolynomial.eval ω)

lemma edmondsEvalMatrix_def {ι R : Type*} [CommSemiring R] (G : SimpleGraph (ι ⊕ ι))
    [DecidableRel G.Adj] (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) :
    edmondsEvalMatrix G ω = (bipartiteEdgeEdmondsMatrix R G).map (MvPolynomial.eval ω) := by rfl

@[simp]
lemma edmondsEvalMatrix_apply {ι R : Type*} [CommSemiring R] (G : SimpleGraph (ι ⊕ ι))
    [DecidableRel G.Adj] (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) (i j : ι) :
    edmondsEvalMatrix G ω i j =
      if h : G.Adj (Sum.inl i) (Sum.inr j) then ω ⟨(i, j), h⟩ else 0 := by
  rw [edmondsEvalMatrix_def, Matrix.map_apply, bipartiteEdgeEdmondsMatrix_apply]
  by_cases h : G.Adj (Sum.inl i) (Sum.inr j) <;> simp [h]

section DecisionProcedures

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Determinant evaluation identity `(edmondsEvalMatrix G ω).det = eval ω (det A)`. -/
theorem det_edmondsEvalMatrix (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj]
    (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) :
    (edmondsEvalMatrix G ω).det =
      MvPolynomial.eval ω (bipartiteEdgeEdmondsMatrix R G).det := by
  rw [edmondsEvalMatrix_def, ← RingHom.mapMatrix_apply, RingHom.map_det]

/-- Single-trial randomized Edmonds decision procedure (`false` if `det = 0`, else `true`). -/
noncomputable def edmondsSingleDecision (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj]
    (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) : Bool :=
  by classical exact decide ((edmondsEvalMatrix G ω).det ≠ 0)

@[simp]
lemma edmondsSingleDecision_eq_false_iff (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj]
    (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) :
    edmondsSingleDecision G ω = false ↔ (edmondsEvalMatrix G ω).det = 0 := by
  classical simp [edmondsSingleDecision]

@[simp]
lemma edmondsSingleDecision_eq_true_iff (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj]
    (ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) :
    edmondsSingleDecision G ω = true ↔ (edmondsEvalMatrix G ω).det ≠ 0 := by
  classical simp [edmondsSingleDecision]

/-- `n`-trial randomized Edmonds decision procedure (`false` if `det = 0` in all `n` trials). -/
noncomputable def edmondsTrialsDecision (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ)
    (ω : Fin n → ({e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R)) : Bool :=
  by classical exact decide (∃ t : Fin n, (edmondsEvalMatrix G (ω t)).det ≠ 0)

@[simp]
lemma edmondsTrialsDecision_eq_false_iff (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ)
    (ω : Fin n → ({e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R)) :
    edmondsTrialsDecision G n ω = false ↔ ∀ t : Fin n, (edmondsEvalMatrix G (ω t)).det = 0 := by
  classical simp [edmondsTrialsDecision]

@[simp]
lemma edmondsTrialsDecision_eq_true_iff (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ)
    (ω : Fin n → ({e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R)) :
    edmondsTrialsDecision G n ω = true ↔ ∃ t : Fin n, (edmondsEvalMatrix G (ω t)).det ≠ 0 := by
  classical simp [edmondsTrialsDecision]

/-- Event that a single trial `edmondsSingleDecision G ω` outputs the wrong answer for `G`. -/
def edmondsSingleWrongEvent (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    Set ({e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R) :=
  {ω | (edmondsSingleDecision G ω = true) ↔ G.IsMatchingFree}

lemma edmondsSingleWrongEvent_def (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    edmondsSingleWrongEvent (R := R) G =
      {ω | (edmondsSingleDecision G ω = true) ↔ G.IsMatchingFree} := by rfl

@[simp]
lemma mem_edmondsSingleWrongEvent_iff {G : SimpleGraph (ι ⊕ ι)} [DecidableRel G.Adj]
    {ω : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R} :
    ω ∈ edmondsSingleWrongEvent G ↔ ((edmondsSingleDecision G ω = true) ↔ G.IsMatchingFree) := by
  rfl

/-- Event that the `n`-trial procedure `edmondsTrialsDecision G n ω` outputs the wrong answer. -/
def edmondsTrialsWrongEvent (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ) :
    Set (Fin n → ({e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R)) :=
  {ω | (edmondsTrialsDecision G n ω = true) ↔ G.IsMatchingFree}

lemma edmondsTrialsWrongEvent_def (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ) :
    edmondsTrialsWrongEvent (R := R) G n =
      {ω | (edmondsTrialsDecision G n ω = true) ↔ G.IsMatchingFree} := by rfl

@[simp]
lemma mem_edmondsTrialsWrongEvent_iff {G : SimpleGraph (ι ⊕ ι)} [DecidableRel G.Adj] {n : ℕ}
    {ω : Fin n → ({e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} → R)} :
    ω ∈ edmondsTrialsWrongEvent G n ↔
      ((edmondsTrialsDecision G n ω = true) ↔ G.IsMatchingFree) := by rfl

/-- When `G.IsMatchingFree`, no single trial ever produces a false positive. -/
theorem edmondsSingleWrongEvent_of_isMatchingFree {G : SimpleGraph (ι ⊕ ι)} [DecidableRel G.Adj]
    (hFree : G.IsMatchingFree) : edmondsSingleWrongEvent (R := R) G = ∅ := by
  ext ω
  simp only [mem_edmondsSingleWrongEvent_iff, hFree, iff_true, edmondsSingleDecision_eq_true_iff,
    Set.mem_empty_iff_false, iff_false, not_not]
  by_contra hdet
  exact isMatchingFree_iff_not_exists_isPerfectMatching.mp hFree
    (exists_isPerfectMatching_of_exists_perm (Matrix.exists_perm_of_det_ne_zero
      (fun i j ↦ G.Adj (Sum.inl i) (Sum.inr j)) (fun i j hadj ↦ by simp [hadj]) hdet))

/-- When `G` admits a perfect matching, the single-trial wrong-decision event coincides with
`zeroSet (bipartiteEdgeEdmondsMatrix R G).det`. -/
theorem edmondsSingleWrongEvent_of_exists_isPerfectMatching {G : SimpleGraph (ι ⊕ ι)}
    [DecidableRel G.Adj] (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    edmondsSingleWrongEvent (R := R) G = zeroSet (bipartiteEdgeEdmondsMatrix R G).det := by
  have hnotFree := not_isMatchingFree_iff_exists_isPerfectMatching.mpr hM
  ext ω; simp [hnotFree, mem_zeroSet_iff, det_edmondsEvalMatrix]

end DecisionProcedures

section WrongProbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability of a wrong decision in a single uniform random trial over `R`. -/
noncomputable def edmondsSingleWrongProb (R : Type*) [CommRing R] [Fintype R]
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] : ℝ :=
  eventProb (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} R)
    (edmondsSingleWrongEvent G)

lemma edmondsSingleWrongProb_def (R : Type*) [CommRing R] [Fintype R]
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    edmondsSingleWrongProb R G =
      eventProb (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} R)
        (edmondsSingleWrongEvent G) := by rfl

/-- Probability of a wrong decision across `n` independent uniform random trials over `R`. -/
noncomputable def edmondsTrialsWrongProb (R : Type*) [CommRing R] [Fintype R]
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ) : ℝ :=
  eventProb (iidPMF (Fin n) (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} R))
    (edmondsTrialsWrongEvent G n)

lemma edmondsTrialsWrongProb_def (R : Type*) [CommRing R] [Fintype R]
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (n : ℕ) :
    edmondsTrialsWrongProb R G n =
      eventProb
        (iidPMF (Fin n) (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} R))
        (edmondsTrialsWrongEvent G n) := by rfl

section WrongProbTheorems

variable {G : SimpleGraph (ι ⊕ ι)} [DecidableRel G.Adj]

/-- No false positives in a single trial: when `G.IsMatchingFree`, the error probability is
`0`. -/
theorem edmondsSingleWrongProb_of_isMatchingFree (R : Type*) [CommRing R] [Fintype R]
    (hFree : G.IsMatchingFree) : edmondsSingleWrongProb R G = 0 := by
  rw [edmondsSingleWrongProb_def, edmondsSingleWrongEvent_of_isMatchingFree hFree,
    eventProb_empty]

/-- No false positives across `n` trials: when `G.IsMatchingFree`, the `n`-trial error probability
is `0` for every `n : ℕ`. -/
theorem edmondsTrialsWrongProb_of_isMatchingFree (R : Type*) [CommRing R] [Fintype R]
    (hFree : G.IsMatchingFree) (n : ℕ) : edmondsTrialsWrongProb R G n = 0 := by
  have hempty : edmondsTrialsWrongEvent (R := R) G n = ∅ := by
    ext ω
    simp only [mem_edmondsTrialsWrongEvent_iff, hFree, iff_true,
      edmondsTrialsDecision_eq_true_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨t, hdet⟩
    have hmem : ω t ∈ edmondsSingleWrongEvent G := by simp [hFree, hdet]
    rw [edmondsSingleWrongEvent_of_isMatchingFree hFree] at hmem; exact hmem
  rw [edmondsTrialsWrongProb_def, hempty, eventProb_empty]

/-- When `G` admits a perfect matching, `edmondsSingleWrongProb F G` equals `zeroProb (det A)`. -/
theorem edmondsSingleWrongProb_of_exists_isPerfectMatching (F : Type*) [Field F] [Fintype F]
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    edmondsSingleWrongProb F G = zeroProb (bipartiteEdgeEdmondsMatrix F G).det := by
  rw [edmondsSingleWrongProb_def, edmondsSingleWrongEvent_of_exists_isPerfectMatching hM,
    zeroProb_def]

/-- When `G` admits a perfect matching, the `n`-trial wrong-decision probability equals
`(edmondsSingleWrongProb R G) ^ n`. -/
theorem edmondsTrialsWrongProb_of_exists_isPerfectMatching (R : Type*) [CommRing R] [Fintype R]
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) (n : ℕ) :
    edmondsTrialsWrongProb R G n = (edmondsSingleWrongProb R G) ^ n := by
  have hnotFree := not_isMatchingFree_iff_exists_isPerfectMatching.mpr hM
  have hev : edmondsTrialsWrongEvent (R := R) G n =
      {ω | ∀ t : Fin n, ω t ∈ edmondsSingleWrongEvent G} := by ext ω; simp [hnotFree]
  rw [edmondsTrialsWrongProb_def, hev, eventProb_iidPMF_forall, edmondsSingleWrongProb_def]

/-- **Schwartz–Zippel single-trial bound**: when `G` has a perfect matching and `q ≥ k + 1`, the
single-trial wrong-decision probability is at most `k / q` and strictly less than `1`. -/
theorem edmondsSingleWrongProb_le_schwartz_zippel (F : Type*) [Field F] [Fintype F]
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) (hq : Fintype.card ι < Fintype.card F) :
    edmondsSingleWrongProb F G ≤ (Fintype.card ι : ℝ) / (Fintype.card F : ℝ) ∧
      (Fintype.card ι : ℝ) / (Fintype.card F : ℝ) < 1 := by
  have hhom := isMultilinearHomogeneous_det_bipartiteEdgeEdmondsMatrix F hBip hM
  have hle : edmondsSingleWrongProb F G ≤ (Fintype.card ι : ℝ) / (Fintype.card F : ℝ) := by
    rw [edmondsSingleWrongProb_of_exists_isPerfectMatching F hM]
    exact zeroProb_le_schwartz_zippel hhom
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact ⟨hle, (div_lt_one hqpos).mpr (by exact_mod_cast hq)⟩

/-- **Schwartz–Zippel `n`-trial bound**: when `G` has a perfect matching and `q ≥ k + 1`, the
`n`-trial wrong-decision probability is at most `(k / q) ^ n` and tends to `0` as `n → ∞`. -/
theorem edmondsTrialsWrongProb_le_schwartz_zippel (F : Type*) [Field F] [Fintype F]
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) (hq : Fintype.card ι < Fintype.card F) :
    (∀ n : ℕ, edmondsTrialsWrongProb F G n ≤
      ((Fintype.card ι : ℝ) / (Fintype.card F : ℝ)) ^ n) ∧
      Filter.Tendsto (edmondsTrialsWrongProb F G) Filter.atTop (nhds 0) := by
  obtain ⟨hsingle, hlt1⟩ := edmondsSingleWrongProb_le_schwartz_zippel F hBip hM hq
  have hpow : ∀ n : ℕ, edmondsTrialsWrongProb F G n ≤
      ((Fintype.card ι : ℝ) / (Fintype.card F : ℝ)) ^ n := fun n ↦ by
    rw [edmondsTrialsWrongProb_of_exists_isPerfectMatching F hM n]
    exact pow_le_pow_left₀ (eventProb_nonneg _ _) hsingle n
  exact ⟨hpow, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1)
    (fun _ ↦ eventProb_nonneg _ _) hpow⟩

/-- **Binary single-trial zero-probability bound** (from Theorem 1): over `ZMod 2`, `det(A) = 0`
occurs with probability at most `1 - 1 / 2 ^ k` when `G` admits a perfect matching. -/
theorem eventProb_det_bipartiteEdgeEdmondsMatrix_zmod2_le
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    eventProb (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} (ZMod 2))
      (zeroSet (bipartiteEdgeEdmondsMatrix (ZMod 2) G).det) ≤
      1 - 1 / (2 : ℝ) ^ Fintype.card ι := by
  rw [← zeroProb_def]
  have hhom := isMultilinearHomogeneous_det_bipartiteEdgeEdmondsMatrix (ZMod 2) hBip hM
  have hle := zeroProb_le hhom
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  rw [hcard] at hle
  have hpow : (1 - (2 : ℝ)⁻¹) ^ Fintype.card ι = 1 / (2 : ℝ) ^ Fintype.card ι := by
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
  linarith

/-- **Binary single-trial decision error bound**: over `ZMod 2`, the single-trial wrong-decision
probability when `G` admits a perfect matching is at most `1 - 1 / 2 ^ k`. -/
theorem edmondsSingleWrongProb_zmod2_le
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    edmondsSingleWrongProb (ZMod 2) G ≤ 1 - 1 / (2 : ℝ) ^ Fintype.card ι := by
  rw [edmondsSingleWrongProb_def, edmondsSingleWrongEvent_of_exists_isPerfectMatching hM]
  exact eventProb_det_bipartiteEdgeEdmondsMatrix_zmod2_le hBip hM

/-- **Binary `n`-trial decision error bound**: over `ZMod 2`, the `n`-trial wrong-decision
probability when `G` has a perfect matching is at most `(1 - 1 / 2 ^ k) ^ n` and tends to `0`. -/
theorem edmondsTrialsWrongProb_zmod2_le
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    (∀ n : ℕ, edmondsTrialsWrongProb (ZMod 2) G n ≤
      (1 - 1 / (2 : ℝ) ^ Fintype.card ι) ^ n) ∧
      Filter.Tendsto (edmondsTrialsWrongProb (ZMod 2) G) Filter.atTop (nhds 0) := by
  have hsingle := edmondsSingleWrongProb_zmod2_le hBip hM
  have hpow : ∀ n : ℕ, edmondsTrialsWrongProb (ZMod 2) G n ≤
      (1 - 1 / (2 : ℝ) ^ Fintype.card ι) ^ n := fun n ↦ by
    rw [edmondsTrialsWrongProb_of_exists_isPerfectMatching (ZMod 2) hM n]
    exact pow_le_pow_left₀ (eventProb_nonneg _ _) hsingle n
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  have hnonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ Fintype.card ι := by
    linarith [div_le_one_of_le₀ h1le (by positivity)]
  have hlt1 : 1 - 1 / (2 : ℝ) ^ Fintype.card ι < 1 := by
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ Fintype.card ι by positivity]
  exact ⟨hpow, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1)
    (fun _ ↦ eventProb_nonneg _ _) hpow⟩

end WrongProbTheorems

end WrongProbs

/-- `PMF.uniformFintype (ZMod 2)` assigns probability `1 / 2` to `0` and `1 / 2` to `1`. -/
theorem uniformFintype_zmod2_probs :
    (PMF.uniformFintype (ZMod 2) 0).toReal = 1 / 2 ∧
      (PMF.uniformFintype (ZMod 2) 1).toReal = 1 / 2 := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  simp [PMF.uniformFintype_apply, hcard]

/-- Under `iidUniformPMF` over `ZMod 2`, each edge variable `ω e` takes values `0` and `1` with
probability `1 / 2` each. -/
theorem iidUniformPMF_zmod2_coord_probs {ι : Type*} [Fintype ι] (G : SimpleGraph (ι ⊕ ι))
    [DecidableRel G.Adj] (e : {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)}) :
    eventProb (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} (ZMod 2))
        {ω | ω e = 0} = 1 / 2 ∧
      eventProb (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} (ZMod 2))
        {ω | ω e = 1} = 1 / 2 := by
  classical
  have hval : ∀ b : ZMod 2,
      eventProb (iidUniformPMF {e : ι × ι // G.Adj (Sum.inl e.1) (Sum.inr e.2)} (ZMod 2))
        {ω | ω e = b} = (PMF.uniformFintype (ZMod 2) b).toReal := fun b ↦ by
    have hmap := congrArg (fun μ : PMF (ZMod 2) ↦ (μ b).toReal)
      (map_eval_iidPMF (PMF.uniformFintype (ZMod 2)) e)
    rw [← iidUniformPMF_def] at hmap
    rw [← hmap, eventProb_def, PMF.toOuterMeasure_apply_fintype, PMF.map_apply, tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω e = b
    · simp [hω]
    · simp [hω, Ne.symm hω]
  rw [hval 0, hval 1]; exact uniformFintype_zmod2_probs

/-! ### Non-degenerate intended-domain witnesses (`C_6` on `Fin 3 ⊕ Fin 3`) -/

/-- The balanced bipartite 6-cycle `C_6` on `Fin 3 ⊕ Fin 3`, connecting `Sum.inl i` to `Sum.inr i`
and `Sum.inr (i + 1)` for each `i : Fin 3`. -/
def bipartiteCycle6 : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => j = i ∨ j = i + 1
    | Sum.inr j, Sum.inl i => j = i ∨ j = i + 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp]
lemma bipartiteCycle6_adj_inl_inr (i j : Fin 3) :
    bipartiteCycle6.Adj (Sum.inl i) (Sum.inr j) ↔ j = i ∨ j = i + 1 := by rfl

/-- Classical decidability of adjacency on `bipartiteCycle6`. -/
noncomputable instance instDecidableRelBipartiteCycle6Adj : DecidableRel bipartiteCycle6.Adj :=
  Classical.decRel _

/-- `bipartiteCycle6` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`, is not
complete bipartite, and admits two distinct perfect-matching permutation transversals. -/
theorem bipartiteCycle6_properties :
    bipartiteCycle6.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      ¬ bipartiteCycle6.Adj (Sum.inl 0) (Sum.inr 2) ∧
      (∃ M : bipartiteCycle6.Subgraph, M.IsPerfectMatching) ∧
      ∃ σ₁ σ₂ : Equiv.Perm (Fin 3), σ₁ ≠ σ₂ ∧
        (∀ i : Fin 3, bipartiteCycle6.Adj (Sum.inl i) (Sum.inr (σ₁ i))) ∧
        (∀ i : Fin 3, bipartiteCycle6.Adj (Sum.inl i) (Sum.inr (σ₂ i))) := by
  have hbip : bipartiteCycle6.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h
    · rintro (i | j) (i' | j') hadj
      · exact False.elim hadj
      · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
      · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
      · exact False.elim hadj
  have hnot : ¬ bipartiteCycle6.Adj (Sum.inl 0) (Sum.inr 2) := by
    rw [bipartiteCycle6_adj_inl_inr]; decide
  have h1 : ∀ i : Fin 3, bipartiteCycle6.Adj (Sum.inl i) (Sum.inr ((1 : Equiv.Perm (Fin 3)) i)) :=
    fun _ ↦ Or.inl rfl
  have h2 : ∀ i : Fin 3,
      bipartiteCycle6.Adj (Sum.inl i) (Sum.inr (Equiv.addRight (1 : Fin 3) i)) :=
    fun _ ↦ Or.inr rfl
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.addRight (1 : Fin 3) := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp h 0; simp at h0
  exact ⟨hbip, hnot, exists_isPerfectMatching_of_exists_perm ⟨1, h1⟩,
    1, Equiv.addRight 1, hne, h1, h2⟩

/-- Concrete instantiation of the general-field Schwartz–Zippel procedure on `bipartiteCycle6`
(`k = 3`) over `GaloisField 2 2` of sharp threshold size `q = 4 = k + 1`, together with the
binary (`ZMod 2`) procedure bound `7 / 8`. -/
theorem bipartiteCycle6_error_bounds_witness :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 4 ∧ Fintype.card (Fin 3) < Fintype.card F ∧
        edmondsSingleWrongProb F bipartiteCycle6 ≤ 3 / 4 ∧
        edmondsSingleWrongProb F bipartiteCycle6 < 1 ∧
        ∀ n : ℕ, edmondsTrialsWrongProb F bipartiteCycle6 n ≤ (3 / 4 : ℝ) ^ n) ∧
      edmondsSingleWrongProb (ZMod 2) bipartiteCycle6 ≤ 7 / 8 ∧
      ∀ n : ℕ, edmondsTrialsWrongProb (ZMod 2) bipartiteCycle6 n ≤ (7 / 8 : ℝ) ^ n := by
  obtain ⟨hbip, _, hM, _⟩ := bipartiteCycle6_properties
  constructor
  · let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    have hcard : Fintype.card (GaloisField 2 2) = 4 := by
      have hc := GaloisField.card 2 (n := 2) (by decide)
      rw [Nat.card_eq_fintype_card] at hc; norm_num at hc; exact hc
    refine ⟨GaloisField 2 2, inferInstance, inferInstance, hcard, by simp [hcard], ?_⟩
    have hlt : Fintype.card (Fin 3) < Fintype.card (GaloisField 2 2) := by simp [hcard]
    obtain ⟨hs1, hs2⟩ := edmondsSingleWrongProb_le_schwartz_zippel (GaloisField 2 2) hbip hM hlt
    obtain ⟨ht, _⟩ := edmondsTrialsWrongProb_le_schwartz_zippel (GaloisField 2 2) hbip hM hlt
    have hdiv : (Fintype.card (Fin 3) : ℝ) / (Fintype.card (GaloisField 2 2) : ℝ) = 3 / 4 := by
      rw [hcard]; norm_num
    rw [hdiv] at hs1 hs2 ht
    exact ⟨hs1, hs1.trans_lt hs2, ht⟩
  · have hz1 := edmondsSingleWrongProb_zmod2_le hbip hM
    obtain ⟨hzt, _⟩ := edmondsTrialsWrongProb_zmod2_le hbip hM
    have h78 : (1 : ℝ) - 1 / (2 : ℝ) ^ Fintype.card (Fin 3) = 7 / 8 := by norm_num
    rw [h78] at hz1 hzt
    exact ⟨hz1, hzt⟩

end Papers.arxiv_2112_05618
