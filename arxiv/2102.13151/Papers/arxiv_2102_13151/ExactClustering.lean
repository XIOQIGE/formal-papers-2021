module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13151.ClusteringLemmas

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact Clustering, Equitable Partition Characterization, and Constructive Examples

This module formalizes Theorem 2 and Example 4 from Section 3 of Bastian Prasse, Karel Devriendt,
and Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric approach"*
(`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Theorem 2 and exact Hadamard-closure equivalence**:
   - Hadamard closure of any partition subspace (`diagVecMul_closed_of_eq_partitionSubspace`),
     the Hadamard-subalgebra-to-equitable-partition theorem
     (`exists_equitable_partition_of_diagVecMul_closed`), the exact iff characterization
     (`exists_equitable_partition_iff_diagVecMul_closed`), the $\mathcal{V}_0 = \{0\}$ corollary
     (`exists_equitable_partition_of_invariantZeroSubspace_bot`), the full direct-sum theorem
     (`exists_equitable_partition_and_zero_eigenvectors`), and the sharp counterexamples when
     opposite nonzero eigenvalues exist (`theorem2_oppositeEigenvalues_counterexample`) or when
     $\mathcal{V}_0 \neq \{0\}$ even for positive semidefinite $B$
     (`theorem2_nonzeroKer_counterexample`).
2. **Five-node synthesis example (Example 4)**:
   - Parametric matrix `example4GeneralMatrix` / `example4Matrix`, invariance and zero-mode
     properties for arbitrary orthogonal modes $y_4, y_5 \in \mathcal{V}^\perp$ and matrices
     $M_1, M_2$ under both curing-rate choices (`isNimfaInvariantSubspace_example4_general`,
     `isNimfaInvariantSubspace_example4Matrix`), and a concrete integer non-vacuity witness
     (`example4Matrix_witness_eq`, `example4_nonvacuity_witness`).

## Main declarations

* `Papers.«arxiv-2102.13151».diagVecMul_closed_of_eq_partitionSubspace`,
  `Papers.«arxiv-2102.13151».exists_equitable_partition_of_diagVecMul_closed`,
  `Papers.«arxiv-2102.13151».exists_equitable_partition_iff_diagVecMul_closed`,
  `Papers.«arxiv-2102.13151».exists_equitable_partition_of_invariantZeroSubspace_bot`,
  `Papers.«arxiv-2102.13151».exists_equitable_partition_and_zero_eigenvectors`
* `Papers.«arxiv-2102.13151».theorem2_oppositeEigenvalues_counterexample`,
  `Papers.«arxiv-2102.13151».theorem2_nonzeroKer_counterexample`
* `Papers.«arxiv-2102.13151».example4Partition`,
  `Papers.«arxiv-2102.13151».example4GeneralMatrix`,
  `Papers.«arxiv-2102.13151».example4Matrix`,
  `Papers.«arxiv-2102.13151».isNimfaInvariantSubspace_example4_general`,
  `Papers.«arxiv-2102.13151».isNimfaInvariantSubspace_example4Matrix`,
  `Papers.«arxiv-2102.13151».example4_nonvacuity_witness`

## Source correspondence

* `\label{theorem:invariant_sets_are_equitable_partitions}` (`main.tex:418-427`, `1607-1711`):
  `diagVecMul_closed_of_eq_partitionSubspace`,
  `exists_equitable_partition_of_diagVecMul_closed`,
  `exists_equitable_partition_iff_diagVecMul_closed`,
  `exists_equitable_partition_of_invariantZeroSubspace_bot`,
  `exists_equitable_partition_and_zero_eigenvectors`,
  `theorem2_oppositeEigenvalues_counterexample`, `theorem2_nonzeroKer_counterexample`
* `\label{example:construct_B_from_y}` (`main.tex:439-472`): `example4Partition`,
  `example4ZeroMode`, `example4OrthModes`, `example4GeneralMatrix`, `example4Matrix`,
  `example4S_alt`, `example4S_het`, `isNimfaInvariantSubspace_example4_general`,
  `isNimfaInvariantSubspace_example4Matrix`, `example4_nonvacuity_witness`

## Formalization notes

* Theorem 2 (`\label{theorem:invariant_sets_are_equitable_partitions}`, `main.tex:418-427`) fails
  under Assumptions 1–4 alone in two independent ways: (a) when $B|_{\mathcal{V}}$ has opposite
  nonzero eigenvalues (`theorem2_oppositeEigenvalues_counterexample`), and (b) when
  $\mathcal{V}_0 \neq \{0\}$ even for positive semidefinite $B$
  (`theorem2_nonzeroKer_counterexample`). Under Assumptions 1–4 and `IsNimfaInvariantSubspace`,
  Hadamard closure of $\mathcal{V}_{\neq 0}$ under `diagVecMul` is both necessary and sufficient
  for $\mathcal{V}_{\neq 0}$ to equal the partition subspace of an equitable partition
  (`exists_equitable_partition_iff_diagVecMul_closed`).
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

/-! ### Finite-dimensional Hadamard subalgebras and Theorem 2 -/

private noncomputable def castPartition {N r s : ℕ} (π : NodePartition N r) (h : r = s) :
    NodePartition N s where
  cell l := π.cell (l.cast h.symm)
  isNodePartition := ⟨fun l ↦ π.cell_nonempty (l.cast h.symm),
    fun l p hlp ↦ π.pairwiseDisjoint (Set.mem_univ _) (Set.mem_univ _)
      fun heq ↦ hlp (by ext; simpa using congr_arg Fin.val heq),
    by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨l, hl⟩ := π.cover i
      exact ⟨l.cast h, by simpa using hl⟩⟩

private theorem isEquitable_castPartition {N r s : ℕ} {π : NodePartition N r} (h : r = s)
    {B : Matrix (Fin N) (Fin N) ℝ} (heq : π.IsEquitable B) :
    (castPartition π h).IsEquitable B := by
  rw [NodePartition.isEquitable_iff]
  intro p l i hi j hj
  exact (π.isEquitable_iff B).mp heq (p.cast h.symm) (l.cast h.symm) i hi j hj

private theorem partitionSubspace_castPartition {N r s : ℕ} (π : NodePartition N r) (h : r = s) :
    (castPartition π h).partitionSubspace = π.partitionSubspace := by
  ext v
  rw [NodePartition.mem_partitionSubspace_iff, NodePartition.mem_partitionSubspace_iff,
    NodePartition.isCellConstantVec_iff, NodePartition.isCellConstantVec_iff]
  exact ⟨fun hv l i hi j hj ↦ hv (l.cast h) i (by simpa [castPartition] using hi) j
      (by simpa [castPartition] using hj),
    fun hv l i hi j hj ↦ hv (l.cast h.symm) i hi j hj⟩

private theorem idempotent_basis_of_diagVecMul_closed {N : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hclosed : ∀ u ∈ U, ∀ v ∈ U, diagVecMul u v ∈ U) :
    let S₀ : Finset (Fin N) := by
      classical
      exact Finset.univ.filter fun i ↦ ∀ u ∈ U, u i = 0
    (WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ S₀ then (0 : ℝ) else 1)) ∈ U ∧
    ∃ (r : ℕ) (cells : Fin r → Finset (Fin N)),
      (∀ l : Fin r, (cells l).Nonempty) ∧
      ((Set.univ : Set (Fin r)).PairwiseDisjoint cells) ∧
      (∀ i : Fin N, i ∉ S₀ ↔ ∃ l : Fin r, i ∈ cells l) ∧
      U = Submodule.span ℝ (Set.range fun l : Fin r ↦
        WithLp.toLp 2 fun i : Fin N ↦ if i ∈ cells l then (1 : ℝ) else 0) := by
  classical
  let S₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ ∀ u ∈ U, u i = 0
  let rel : Fin N → Fin N → Prop := fun i j ↦ ∀ u ∈ U, u i = u j
  have hrel_refl : ∀ i, rel i i := fun _ _ _ ↦ rfl
  have hrel_symm : ∀ {i j}, rel i j → rel j i := fun h u hu ↦ (h u hu).symm
  have hrel_trans : ∀ {i j k}, rel i j → rel j k → rel i k :=
    fun hij hjk u hu ↦ (hij u hu).trans (hjk u hu)
  let cl : Fin N → Finset (Fin N) := fun i ↦ Finset.univ.filter fun j ↦ rel i j
  have hmem_cl (i j : Fin N) : j ∈ cl i ↔ rel i j := by simp [cl]
  have hcl_self (i : Fin N) : i ∈ cl i := (hmem_cl i i).mpr (hrel_refl i)
  have hcl_eq_or_disj (i j : Fin N) : cl i = cl j ∨ Disjoint (cl i) (cl j) := by
    by_cases hij : rel i j
    · left; ext k; rw [hmem_cl, hmem_cl]
      exact ⟨fun h ↦ hrel_trans (hrel_symm hij) h, fun h ↦ hrel_trans hij h⟩
    · right; rw [Finset.disjoint_left]; intro k hki hkj
      exact hij (hrel_trans ((hmem_cl i k).mp hki) (hrel_symm ((hmem_cl j k).mp hkj)))
  have hcl_disj_S₀ {i : Fin N} (hi : i ∉ S₀) : Disjoint (cl i) S₀ := by
    rw [Finset.disjoint_left]; intro j hji hj0; apply hi
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, fun u hu ↦ ?_⟩
    rw [(hmem_cl i j).mp hji u hu]; exact (Finset.mem_filter.mp hj0).2 u hu
  have hind_mem (i : Fin N) (hi : i ∉ S₀) :
      WithLp.toLp 2 (fun j : Fin N ↦ if j ∈ cl i then (1 : ℝ) else 0) ∈ U := by
    have hex_nz : ∃ u ∈ U, u i ≠ 0 := by
      by_contra h; push Not at h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hsep : ∀ j : Fin N, ¬ rel i j → ∃ u ∈ U, u i = 1 ∧ u j = 0 := fun j hij ↦ by
      have hex_diff : ∃ v ∈ U, v i ≠ v j := by by_contra h; push Not at h; exact hij h
      obtain ⟨v, hvU, hvij⟩ := hex_diff
      obtain ⟨u₀, hu₀U, hu₀i⟩ := hex_nz
      by_cases hvj0 : v j = 0
      · have hvi0 : v i ≠ 0 := by rw [hvj0] at hvij; exact hvij
        exact ⟨(v i)⁻¹ • v, U.smul_mem _ hvU, by simp [inv_mul_cancel₀ hvi0], by simp [hvj0]⟩
      · by_cases hvi0 : v i = 0
        · let w := u₀ - (u₀ j / v j) • v
          have hwU : w ∈ U := U.sub_mem hu₀U (U.smul_mem _ hvU)
          have hwi : w i = u₀ i := by simp [w, hvi0]
          have hwj : w j = 0 := by
            simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hvj0]; ring
          exact ⟨(u₀ i)⁻¹ • w, U.smul_mem _ hwU, by simp [hwi, inv_mul_cancel₀ hu₀i], by simp [hwj]⟩
        · let w := diagVecMul v v - v j • v
          have hwU : w ∈ U := U.sub_mem (hclosed v hvU v hvU) (U.smul_mem _ hvU)
          have hwi : w i = v i * (v i - v j) := by
            simp only [w, PiLp.sub_apply, diagVecMul_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hwi_ne : w i ≠ 0 := by rw [hwi]; exact mul_ne_zero hvi0 (sub_ne_zero.mpr hvij)
          have hwj : w j = 0 := by
            simp only [w, PiLp.sub_apply, diagVecMul_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact ⟨(w i)⁻¹ • w, U.smul_mem _ hwU, by simp [inv_mul_cancel₀ hwi_ne], by simp [hwj]⟩
    let T : Finset (Fin N) := Finset.univ.filter fun j ↦ ¬ rel i j
    have hprod_mem : ∀ s : Finset (Fin N), s ⊆ T → ∃ w ∈ U, w i = 1 ∧ ∀ j ∈ s, w j = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        intro _; obtain ⟨u₀, hu₀U, hu₀i⟩ := hex_nz
        exact ⟨(u₀ i)⁻¹ • u₀, U.smul_mem _ hu₀U, by simp [inv_mul_cancel₀ hu₀i], by simp⟩
      | @insert a s _ ih =>
        intro hs
        obtain ⟨w₁, hw₁U, hw₁i, hw₁s⟩ := ih (Subset.trans (Finset.subset_insert a s) hs)
        have haT : ¬ rel i a := (Finset.mem_filter.mp (hs (Finset.mem_insert_self a s))).2
        obtain ⟨w₂, hw₂U, hw₂i, hw₂a⟩ := hsep a haT
        refine ⟨diagVecMul w₁ w₂, hclosed w₁ hw₁U w₂ hw₂U, by simp [hw₁i, hw₂i], fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simp [hw₂a]
        · simp [hw₁s j hjs]
    obtain ⟨w, hwU, hwi, hwT⟩ := hprod_mem T (Finset.Subset.refl T)
    have hweq : w = WithLp.toLp 2 (fun j : Fin N ↦ if j ∈ cl i then (1 : ℝ) else 0) := by
      ext j; by_cases hj : j ∈ cl i
      · simp only [hj, ↓reduceIte]; rw [← (hmem_cl i j).mp hj w hwU, hwi]
      · simp only [hj, ↓reduceIte]
        exact hwT j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rwa [hmem_cl] at hj⟩)
    rwa [← hweq]
  let C : Finset (Finset (Fin N)) := (Finset.univ.filter fun i ↦ i ∉ S₀).image cl
  let eC : Fin C.card ≃ {A : Finset (Fin N) // A ∈ C} := (Fintype.equivFinOfCardEq (by simp)).symm
  let cells : Fin C.card → Finset (Fin N) := fun l ↦ (eC l).1
  have hcells_rep (l : Fin C.card) : ∃ i : Fin N, i ∉ S₀ ∧ cl i = cells l := by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (eC l).2
    exact ⟨i, (Finset.mem_filter.mp hi).2, heq⟩
  have hcells_nonempty (l : Fin C.card) : (cells l).Nonempty := by
    obtain ⟨i, -, heq⟩ := hcells_rep l; exact ⟨i, heq ▸ hcl_self i⟩
  have hcells_disj : (Set.univ : Set (Fin C.card)).PairwiseDisjoint cells := by
    intro l _ p _ hlp; dsimp only [Function.onFun]
    obtain ⟨i, -, hci⟩ := hcells_rep l; obtain ⟨j, -, hcj⟩ := hcells_rep p
    rw [← hci, ← hcj]
    rcases hcl_eq_or_disj i j with heq | hdisj
    · exact (hlp (eC.injective (Subtype.ext (hci.symm.trans (heq.trans hcj))))).elim
    · exact hdisj
  have hcells_cover (i : Fin N) : i ∉ S₀ ↔ ∃ l : Fin C.card, i ∈ cells l := by
    constructor
    · intro hi
      have hcli : cl i ∈ C :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      refine ⟨eC.symm ⟨cl i, hcli⟩, ?_⟩
      change i ∈ (eC (eC.symm ⟨cl i, hcli⟩)).1; rw [eC.apply_symm_apply]; exact hcl_self i
    · rintro ⟨l, hil⟩; obtain ⟨j, hj, hcj⟩ := hcells_rep l; rw [← hcj] at hil
      exact Finset.disjoint_left.mp (hcl_disj_S₀ hj) hil
  have hcells_ind (l : Fin C.card) :
      WithLp.toLp 2 (fun j : Fin N ↦ if j ∈ cells l then (1 : ℝ) else 0) ∈ U := by
    obtain ⟨i, hi, hci⟩ := hcells_rep l; rw [← hci]; exact hind_mem i hi
  have hnot_mem_of_S₀ {i : Fin N} (hi : i ∈ S₀) (l : Fin C.card) : i ∉ cells l := fun h ↦
    ((hcells_cover i).mpr ⟨l, h⟩) hi
  have hnot_mem_other {i : Fin N} {l l₀ : Fin C.card} (hl₀ : i ∈ cells l₀) (hne : l ≠ l₀) :
      i ∉ cells l := fun h ↦
    Finset.disjoint_left.mp (hcells_disj (Set.mem_univ l) (Set.mem_univ l₀) hne) h hl₀
  have hua_eq : WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ S₀ then (0 : ℝ) else 1) =
      ∑ l : Fin C.card, WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ cells l then (1 : ℝ) else 0) := by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]; by_cases hi : i ∈ S₀
    · simp only [hi, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hnot_mem_of_S₀ hi l]
    · simp only [hi, ↓reduceIte]; obtain ⟨l₀, hl₀⟩ := (hcells_cover i).mp hi; symm
      rw [Finset.sum_eq_single l₀]
      · simp [hl₀]
      · intro l _ hne; simp [hnot_mem_other hl₀ hne]
      · simp
  have hua_mem : WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ S₀ then (0 : ℝ) else 1) ∈ U := by
    rw [hua_eq]; exact Submodule.sum_mem U fun l _ ↦ hcells_ind l
  have hU_eq : U = Submodule.span ℝ (Set.range fun l : Fin C.card ↦
      WithLp.toLp 2 fun i : Fin N ↦ if i ∈ cells l then (1 : ℝ) else 0) := by
    apply le_antisymm
    · intro u hu
      have hrep : u = ∑ l : Fin C.card, u (hcells_nonempty l).choose •
          WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ cells l then (1 : ℝ) else 0) := by
        ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]; by_cases hi : i ∈ S₀
        · rw [(Finset.mem_filter.mp hi).2 u hu]; symm
          exact Finset.sum_eq_zero fun l _ ↦ by simp [hnot_mem_of_S₀ hi l]
        · obtain ⟨l₀, hl₀⟩ := (hcells_cover i).mp hi; symm; rw [Finset.sum_eq_single l₀]
          · simp only [PiLp.smul_apply, smul_eq_mul, hl₀, ↓reduceIte, mul_one]
            obtain ⟨j, -, hcj⟩ := hcells_rep l₀
            exact ((hmem_cl j _).mp (hcj.symm ▸ (hcells_nonempty l₀).choose_spec) u hu).symm.trans
              ((hmem_cl j i).mp (hcj.symm ▸ hl₀) u hu)
          · intro l _ hne; simp [hnot_mem_other hl₀ hne]
          · simp
      rw [hrep]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact hcells_ind l
  exact ⟨hua_mem, C.card, cells, hcells_nonempty, hcells_disj, hcells_cover, hU_eq⟩

/-- Any subspace equal to a partition subspace $\mathcal{V}_\pi$ is closed under entrywise
multiplication (`diagVecMul`). -/
theorem diagVecMul_closed_of_eq_partitionSubspace {N r : ℕ} (π : NodePartition N r)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hU : U = π.partitionSubspace) :
    ∀ u ∈ U, ∀ v ∈ U, diagVecMul u v ∈ U := by
  intro u hu v hv
  rw [hU, NodePartition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
    at hu hv ⊢
  intro l i hi j hj
  simp only [diagVecMul_apply, hu l i hi j hj, hv l i hi j hj]

/-- **Theorem 2 (subalgebra-to-equitable-partition form)**: Under Assumptions 1–4,
`IsNimfaInvariantSubspace δ B V`, and closure of $\mathcal{V}_{\neq 0}$ under `diagVecMul`,
letting $m_1 = \dim \mathcal{V}_{\neq 0}$, there exists a node partition
$\pi : \mathrm{NodePartition}\, N\, m_1$ such that $\pi$ is equitable for $B$ and
$\mathcal{V}_{\neq 0} = \mathcal{V}_\pi$. -/
theorem exists_equitable_partition_of_diagVecMul_closed {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h2 : NimfaAssumption2 V)
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V)
    (hclosed : ∀ u ∈ invariantNonzeroSubspace B V, ∀ v ∈ invariantNonzeroSubspace B V,
      diagVecMul u v ∈ invariantNonzeroSubspace B V) :
    ∃ π : NodePartition N (Module.finrank ℝ (invariantNonzeroSubspace B V)),
      π.IsEquitable B ∧ invariantNonzeroSubspace B V = π.partitionSubspace := by
  have hS₀ : invariantNonzeroVanishingNodes B V = ∅ :=
    invariantNonzeroVanishingNodes_eq_empty h1 h2 h3 h4 hinv
  obtain ⟨-, r, cells, hnonempty, hdisj, hcover, hspan⟩ :=
    idempotent_basis_of_diagVecMul_closed (invariantNonzeroSubspace B V) hclosed
  have hnot_vanish : ∀ i : Fin N, ¬ ∀ u ∈ invariantNonzeroSubspace B V, u i = 0 := fun i h ↦
    Finset.notMem_empty i (hS₀ ▸ (mem_invariantNonzeroVanishingNodes_iff B V i).mpr h)
  let π₀ : NodePartition N r :=
    { cell := cells
      isNodePartition := ⟨hnonempty, fun _ _ hne ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) hne,
        by ext i; simpa using (hcover i).mp (by simpa using hnot_vanish i)⟩ }
  have hsub_eq : invariantNonzeroSubspace B V = π₀.partitionSubspace := by
    rw [hspan, NodePartition.partitionSubspace_def, podSubspace_def]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
      have hvec : WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ cells l then (1 : ℝ) else 0) =
          Real.sqrt (π₀.cell l).card • π₀.agitationMode l := by
        have hpos : (0 : ℝ) < (π₀.cell l).card := Nat.cast_pos.mpr (π₀.card_cell_pos l)
        have hne : Real.sqrt (π₀.cell l).card ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
        ext i; by_cases hi : i ∈ cells l
        · simp only [hi, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
            NodePartition.agitationMode_apply, π₀]
          field_simp
        · simp [hi, π₀]
      dsimp only; rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
      have hvec : π₀.agitationMode l = (1 / Real.sqrt (π₀.cell l).card) •
          WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ cells l then (1 : ℝ) else 0) := by
        ext i; by_cases hi : i ∈ cells l <;> simp [hi, π₀]
      rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hB_symm : B.IsSymm := ((nimfaAssumption4_iff B).mp h4).1
  have heq_π₀ : π₀.IsEquitable B := by
    rw [NodePartition.isEquitable_iff]; intro p l i hi j hj
    let ind_l : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun k : Fin N ↦ if k ∈ π₀.cell l then (1 : ℝ) else 0
    have hind_mem : ind_l ∈ invariantNonzeroSubspace B V := by
      rw [hsub_eq, NodePartition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
      intro q a ha b hb; by_cases hql : q = l
      · subst hql; simp [ind_l, ha, hb]
      · have hna : a ∉ π₀.cell l := fun h ↦
          Finset.disjoint_left.mp (π₀.pairwiseDisjoint (Set.mem_univ q) (Set.mem_univ l) hql) ha h
        have hnb : b ∉ π₀.cell l := fun h ↦
          Finset.disjoint_left.mp (π₀.pairwiseDisjoint (Set.mem_univ q) (Set.mem_univ l) hql) hb h
        simp [ind_l, hna, hnb]
    have hBind : B.toEuclideanLin ind_l ∈ π₀.partitionSubspace :=
      hsub_eq ▸ toEuclideanLin_mem_invariantNonzeroSubspace h1 hB_symm hinv hind_mem
    have hval := (π₀.isCellConstantVec_iff _).mp
      ((π₀.mem_partitionSubspace_iff _).mp hBind) p i hi j hj
    have hsum_eq (a : Fin N) : B.toEuclideanLin ind_l a = ∑ k ∈ π₀.cell l, B a k := by
      simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, ind_l, mul_ite,
        mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext k; simp
    rw [hsum_eq i, hsum_eq j] at hval; exact hval
  have hr_eq : r = Module.finrank ℝ (invariantNonzeroSubspace B V) := by
    rw [hsub_eq, π₀.finrank_partitionSubspace]
  exact ⟨castPartition π₀ hr_eq, isEquitable_castPartition hr_eq heq_π₀,
    hsub_eq.trans (partitionSubspace_castPartition π₀ hr_eq).symm⟩

/-- **Theorem 2 (exact Hadamard-closure iff characterization)**: Under Assumptions 1–4 and
`IsNimfaInvariantSubspace δ B V`, $\mathcal{V}_{\neq 0}$ equals $\mathcal{V}_\pi$ for an
equitable partition $\pi : \mathrm{NodePartition}\, N\, (\dim \mathcal{V}_{\neq 0})$ of $B$
if and only if $\mathcal{V}_{\neq 0}$ is closed under entrywise multiplication `diagVecMul`. -/
theorem exists_equitable_partition_iff_diagVecMul_closed {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h2 : NimfaAssumption2 V)
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V) :
    (∃ π : NodePartition N (Module.finrank ℝ (invariantNonzeroSubspace B V)),
      π.IsEquitable B ∧ invariantNonzeroSubspace B V = π.partitionSubspace) ↔
    (∀ u ∈ invariantNonzeroSubspace B V, ∀ v ∈ invariantNonzeroSubspace B V,
      diagVecMul u v ∈ invariantNonzeroSubspace B V) :=
  ⟨fun ⟨π, _, hsub⟩ ↦ diagVecMul_closed_of_eq_partitionSubspace π hsub,
    exists_equitable_partition_of_diagVecMul_closed h1 h2 h3 h4 hinv⟩

/-- **Theorem 2 ($\mathcal{V}_0 = \{0\}$ corollary)**: Under Assumptions 1–4,
`IsNimfaInvariantSubspace δ B V`, $\mathcal{V}_0 = \{0\}$, and
`HasNoOppositeNonzeroEigenvalues B V`, there exists an equitable partition
$\pi : \mathrm{NodePartition}\, N\, (\dim \mathcal{V})$ of $B$ such that
$\mathcal{V} = \mathcal{V}_\pi$. -/
theorem exists_equitable_partition_of_invariantZeroSubspace_bot {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h2 : NimfaAssumption2 V)
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V)
    (h0 : invariantZeroSubspace B V = ⊥) (hno : HasNoOppositeNonzeroEigenvalues B V) :
    ∃ π : NodePartition N (Module.finrank ℝ V),
      π.IsEquitable B ∧ V = π.partitionSubspace := by
  have hB_symm : B.IsSymm := ((nimfaAssumption4_iff B).mp h4).1
  have hL3 : ∀ v ∈ invariantNonzeroSubspace B V, ∀ w ∈ Vᗮ, diagVecMul w v ∈ Vᗮ :=
    fun _ hv _ hw ↦ diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace h1 hB_symm hinv hno hv hw
  have hclosed : ∀ u ∈ invariantNonzeroSubspace B V, ∀ v ∈ invariantNonzeroSubspace B V,
      diagVecMul u v ∈ invariantNonzeroSubspace B V :=
    fun _ hu _ hv ↦ diagVecMul_mem_invariantNonzeroSubspace_of_bot h0 hL3 hu hv
  have hVeq : invariantNonzeroSubspace B V = V := by
    have h := invariantNonzeroSubspace_sup_invariantZeroSubspace B V
    rwa [h0, sup_bot_eq] at h
  obtain ⟨π₀, hπ_eq, hπ_sub⟩ :=
    exists_equitable_partition_of_diagVecMul_closed h1 h2 h3 h4 hinv hclosed
  have hrank : Module.finrank ℝ (invariantNonzeroSubspace B V) = Module.finrank ℝ V := by rw [hVeq]
  exact ⟨castPartition π₀ hrank, isEquitable_castPartition hrank hπ_eq,
    hVeq.symm.trans (hπ_sub.trans (partitionSubspace_castPartition π₀ hrank).symm)⟩

/-- **Theorem 2 (full direct-sum form matching `main.tex:419-426`)**: Under Assumptions 1–4,
`IsNimfaInvariantSubspace δ B V`, and Hadamard closure of $\mathcal{V}_{\neq 0}$, we have
$\mathcal{V} = \mathcal{V}_{\neq 0} \oplus \mathcal{V}_0$, an equitable partition $\pi$ with
$\mathcal{V}_{\neq 0} = \mathcal{V}_\pi$, and an eigenbasis characterization of $\mathcal{V}_0$. -/
theorem exists_equitable_partition_and_zero_eigenvectors {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h2 : NimfaAssumption2 V)
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V)
    (hclosed : ∀ u ∈ invariantNonzeroSubspace B V, ∀ v ∈ invariantNonzeroSubspace B V,
      diagVecMul u v ∈ invariantNonzeroSubspace B V) :
    invariantNonzeroSubspace B V ⊔ invariantZeroSubspace B V = V ∧
      Disjoint (invariantNonzeroSubspace B V) (invariantZeroSubspace B V) ∧
      (∃ π : NodePartition N (Module.finrank ℝ (invariantNonzeroSubspace B V)),
        π.IsEquitable B ∧ invariantNonzeroSubspace B V = π.partitionSubspace) ∧
      (Module.finrank ℝ (invariantNonzeroSubspace B V) = Module.finrank ℝ V →
        invariantZeroSubspace B V = ⊥) ∧
      ∃ (φ : Fin N ≃ Fin N) (x : Fin N → EuclideanSpace ℝ (Fin N)),
        Orthonormal ℝ x ∧
        (∀ i : Fin N, B.toEuclideanLin (x i) =
          orderedEigenvalues ((nimfaAssumption4_iff B).mp h4).1 i • x i) ∧
        invariantZeroSubspace B V = Submodule.span ℝ {v | ∃ k : Fin N,
          k.val < Module.finrank ℝ V ∧
          orderedEigenvalues ((nimfaAssumption4_iff B).mp h4).1 (φ k) = 0 ∧ x (φ k) = v} := by
  have hB_symm : B.IsSymm := ((nimfaAssumption4_iff B).mp h4).1
  refine ⟨invariantNonzeroSubspace_sup_invariantZeroSubspace B V,
    disjoint_invariantNonzeroSubspace_invariantZeroSubspace B V,
    exists_equitable_partition_of_diagVecMul_closed h1 h2 h3 h4 hinv hclosed, ?_, ?_⟩
  · intro hdim
    have hsum := finrank_eq_finrank_invariantNonzeroSubspace_add_invariantZeroSubspace B V
    exact Submodule.finrank_eq_zero.mp (by omega)
  · obtain ⟨φ, x, hx_orth, hBx, hV, -⟩ :=
      exists_eigenbasis_perm_of_isNimfaInvariantSubspace h1 hB_symm hinv
    exact ⟨φ, x, hx_orth, hBx, invariantZeroSubspace_eq_span_eigenbasis hB_symm hBx hV⟩

private theorem vec_eq_four {α : Type*} {a b c d : α} (i : Fin 4) :
    (![a, b, c, d] : Fin 4 → α) i =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else d := by
  fin_cases i <;> rfl

/-- **Counterexample A to Theorem 2**: For `exactClusterCounterexampleB` and
`exactClusterCounterexampleV`, all four standing assumptions and `IsNimfaInvariantSubspace` hold
and $\mathcal{V}_0 = \{0\}$, yet no node partition $\pi$ of any size $r$ satisfies
$\mathcal{V} = \mathcal{V}_\pi$. -/
theorem theorem2_oppositeEigenvalues_counterexample :
    let δ : Fin 4 → ℝ := fun _ ↦ 1
    let B := exactClusterCounterexampleB
    let V := exactClusterCounterexampleV
    NimfaAssumption1 δ V ∧ NimfaAssumption2 V ∧ NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
      IsNimfaInvariantSubspace δ B V ∧ invariantZeroSubspace B V = ⊥ ∧
      ∀ (r : ℕ) (π : NodePartition 4 r), V ≠ π.partitionSubspace := by
  obtain ⟨h1, h2, h3, h4, hinv, hzero⟩ := exactClusterCounterexample_assumptions
  refine ⟨h1, h2, h3, h4, hinv, hzero, fun r π hEq ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0]
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 1]
  have hclosed : diagVecMul u v ∈ exactClusterCounterexampleV := by
    have hu : u ∈ π.partitionSubspace :=
      hEq ▸ (mem_exactClusterCounterexampleV_iff u).mpr (by simp [u])
    have hv : v ∈ π.partitionSubspace :=
      hEq ▸ (mem_exactClusterCounterexampleV_iff v).mpr (by simp [v])
    rw [hEq, NodePartition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
    intro l i hi j hj
    simp only [diagVecMul_apply,
      (π.isCellConstantVec_iff u).mp ((π.mem_partitionSubspace_iff u).mp hu) l i hi j hj,
      (π.isCellConstantVec_iff v).mp ((π.mem_partitionSubspace_iff v).mp hv) l i hi j hj]
  have huv := (mem_exactClusterCounterexampleV_iff (diagVecMul u v)).mp hclosed
  simp only [diagVecMul_apply, u, v, vec_eq_four, ↓reduceIte, Fin.reduceEq] at huv
  norm_num at huv

/-- The positive semidefinite rank-$1$ symmetric irreducible infection rate matrix
$B_{\mathrm{psd}} = (1, 2, 1, 2)^T (1, 2, 1, 2)$ for Counterexample B. -/
def nonzeroKerCounterexampleB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 2, 1, 2], ![2, 4, 2, 4], ![1, 2, 1, 2], ![2, 4, 2, 4]]

theorem nonzeroKerCounterexampleB_def :
    nonzeroKerCounterexampleB =
      Matrix.of ![![1, 2, 1, 2], ![2, 4, 2, 4], ![1, 2, 1, 2], ![2, 4, 2, 4]] := by rfl

@[simp, grind =]
theorem nonzeroKerCounterexampleB_apply (i j : Fin 4) :
    nonzeroKerCounterexampleB i j =
      Matrix.of ![![1, 2, 1, 2], ![2, 4, 2, 4], ![1, 2, 1, 2], ![2, 4, 2, 4]] i j := by rfl

/-- The $2$-dimensional invariant subspace $\mathcal{V} = \mathrm{span}\{(1, 0, 1, 0)^T,
(0, 1, 0, 1)^T\} \subseteq \mathbb{R}^4$ for Counterexample B. -/
noncomputable def nonzeroKerCounterexampleV : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  podSubspace ![WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0], WithLp.toLp 2 ![0, 1, 0, 1]]

theorem nonzeroKerCounterexampleV_def :
    nonzeroKerCounterexampleV =
      podSubspace ![WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0], WithLp.toLp 2 ![0, 1, 0, 1]] := by rfl

private theorem mem_nonzeroKerCounterexampleV_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ nonzeroKerCounterexampleV ↔ v 0 = v 2 ∧ v 1 = v 3 := by
  rw [nonzeroKerCounterexampleV_def, mem_podSubspace_iff_exists_podRecon]
  constructor
  · rintro ⟨c, rfl⟩; simp [podRecon_apply, Fin.sum_univ_two]
  · rintro ⟨h02, h13⟩
    refine ⟨![v 0, v 1], ?_⟩
    ext i; fin_cases i <;> simp [podRecon_apply, Fin.sum_univ_two, h02, h13]

/-- **Counterexample B to Theorem 2 (nonzero kernel, positive semidefinite $B$)**:
For `nonzeroKerCounterexampleB` (rank $1$, positive semidefinite, symmetric, irreducible) and
`nonzeroKerCounterexampleV`, all four standing assumptions, `IsNimfaInvariantSubspace`, and
`HasNoOppositeNonzeroEigenvalues` hold with $\dim \mathcal{V}_{\neq 0} = 1$, yet no partition
$\pi : \mathrm{NodePartition}\, 4\, r$ satisfies $\mathcal{V}_{\neq 0} = \mathcal{V}_\pi$ (and at
$r = 1$, $\pi$ is not equitable for $B_{\mathrm{psd}}$). -/
theorem theorem2_nonzeroKer_counterexample :
    let δ : Fin 4 → ℝ := fun _ ↦ 1
    let B := nonzeroKerCounterexampleB
    let V := nonzeroKerCounterexampleV
    B.PosSemidef ∧
      NimfaAssumption1 δ V ∧ NimfaAssumption2 V ∧ NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
      IsNimfaInvariantSubspace δ B V ∧
      HasNoOppositeNonzeroEigenvalues B V ∧
      Module.finrank ℝ (invariantNonzeroSubspace B V) = 1 ∧
      ∀ (r : ℕ) (π : NodePartition 4 r),
        invariantNonzeroSubspace B V ≠ π.partitionSubspace ∧ (r = 1 → ¬ π.IsEquitable B) := by
  have hsymm : nonzeroKerCounterexampleB.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonzeroKerCounterexampleB_def]
  have hpsd : nonzeroKerCounterexampleB.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
      fun x ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial,
      nonzeroKerCounterexampleB_apply, Matrix.of_apply, vec_eq_four, ↓reduceIte, Fin.reduceEq]
    nlinarith [sq_nonneg (x 0 + 2 * x 1 + x 2 + 2 * x 3)]
  have h1 := nimfaAssumption1_of_const (1 : ℝ) nonzeroKerCounterexampleV
  have h2 : NimfaAssumption2 nonzeroKerCounterexampleV := (nimfaAssumption2_iff _).mpr
    ⟨allOnesVec 4, (mem_nonzeroKerCounterexampleV_iff _).mpr (by simp), fun _ ↦ by simp⟩
  have h3 : NimfaAssumption3 (fun _ : Fin 4 ↦ (1 : ℝ)) nonzeroKerCounterexampleB :=
    (nimfaAssumption3_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [nonzeroKerCounterexampleB_def]⟩
  have h4 : NimfaAssumption4 nonzeroKerCounterexampleB := by
    rw [nimfaAssumption4_iff]; refine ⟨hsymm, ?_⟩
    rw [Matrix.isIrreducible_iff_exists_pow_pos ((nimfaAssumption3_iff _ _).mp h3).2]
    intro i j; refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one]
    fin_cases i <;> fin_cases j <;> norm_num [nonzeroKerCounterexampleB_def]
  have hinv : IsNimfaInvariantSubspace (fun _ : Fin 4 ↦ (1 : ℝ)) nonzeroKerCounterexampleB
      nonzeroKerCounterexampleV := by
    rw [isNimfaInvariantSubspace_iff]; intro v hv
    obtain ⟨hv02, hv13⟩ := (mem_nonzeroKerCounterexampleV_iff v).mp hv
    rw [mem_nonzeroKerCounterexampleV_iff]
    simp only [nimfaField_apply, Fin.sum_univ_four, nonzeroKerCounterexampleB_apply,
      Matrix.of_apply, Fin.isValue, vec_eq_four, ↓reduceIte, Fin.reduceEq]
    rw [← hv02, ← hv13]; constructor <;> ring
  have hno := hasNoOppositeNonzeroEigenvalues_of_posSemidef (V := nonzeroKerCounterexampleV) hpsd
  let u₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 2, 1, 2]
  have hnz_eq : invariantNonzeroSubspace nonzeroKerCounterexampleB nonzeroKerCounterexampleV =
      Submodule.span ℝ ({u₀} : Set (EuclideanSpace ℝ (Fin 4))) := by
    apply le_antisymm
    · intro v hv; rw [mem_invariantNonzeroSubspace_iff] at hv
      obtain ⟨hv02, hv13⟩ := (mem_nonzeroKerCounterexampleV_iff v).mp hv.1
      let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(2 : ℝ), -1, 2, -1]
      have hz_mem : z ∈ invariantZeroSubspace nonzeroKerCounterexampleB
          nonzeroKerCounterexampleV := by
        rw [mem_invariantZeroSubspace_iff, mem_nonzeroKerCounterexampleV_iff]
        refine ⟨by simp [z], ?_⟩
        ext i; simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
            nonzeroKerCounterexampleB_apply, Matrix.of_apply, z, vec_eq_four, ↓reduceIte,
            Fin.reduceEq, PiLp.zero_apply] <;> norm_num
      have horth := (Submodule.mem_orthogonal' _ v).mp hv.2 z hz_mem
      rw [PiLp.inner_apply, Fin.sum_univ_four] at horth
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, z, vec_eq_four, ↓reduceIte,
        Fin.reduceEq] at horth
      have hv1_eq : v 1 = 2 * v 0 := by linarith
      rw [Submodule.mem_span_singleton]; refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [u₀, vec_eq_four] <;> linarith
    · rw [Submodule.span_singleton_le_iff_mem, mem_invariantNonzeroSubspace_iff]
      refine ⟨(mem_nonzeroKerCounterexampleV_iff u₀).mpr (by simp [u₀]), ?_⟩
      refine (Submodule.mem_orthogonal' _ u₀).mpr fun z hz ↦ ?_
      rw [mem_invariantZeroSubspace_iff] at hz
      have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hz.2
      simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.isValue, nonzeroKerCounterexampleB_apply, Matrix.of_apply,
        vec_eq_four, ↓reduceIte, Fin.reduceEq, PiLp.zero_apply] at h0
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, u₀, vec_eq_four, ↓reduceIte,
        Fin.reduceEq]
      linarith
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    have := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) h; simp [u₀] at this
  have hfin1 : Module.finrank ℝ (invariantNonzeroSubspace nonzeroKerCounterexampleB
      nonzeroKerCounterexampleV) = 1 := by
    rw [hnz_eq, finrank_span_singleton hu₀_ne]
  refine ⟨hpsd, h1, h2, h3, h4, hinv, hno, hfin1, fun r π ↦ ?_⟩
  refine ⟨fun hEq ↦ ?_, fun hr heq ↦ ?_⟩
  · have hr1 : r = 1 := by rw [← π.finrank_partitionSubspace, ← hEq, hfin1]
    subst hr1
    have hcell0 : π.cell 0 = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]; obtain ⟨l, hl⟩ := π.cover i
      fin_cases l; exact hl
    have hu₀_mem : u₀ ∈ π.partitionSubspace :=
      hEq ▸ hnz_eq.symm ▸ Submodule.subset_span (Set.mem_singleton u₀)
    have h01 := (π.isCellConstantVec_iff u₀).mp
      ((π.mem_partitionSubspace_iff u₀).mp hu₀_mem) 0 0 (by simp [hcell0]) 1 (by simp [hcell0])
    simp [u₀] at h01
  · subst hr
    have hcell0 : π.cell 0 = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]; obtain ⟨l, hl⟩ := π.cover i
      fin_cases l; exact hl
    have h01 := (π.isEquitable_iff nonzeroKerCounterexampleB).mp heq 0 0 0
      (by simp [hcell0]) 1 (by simp [hcell0])
    rw [hcell0, Fin.sum_univ_four, Fin.sum_univ_four] at h01
    norm_num [nonzeroKerCounterexampleB_apply] at h01

/-! ### Example 4: Five-node constructive synthesis (`\label{example:construct_B_from_y}`) -/

/-- The $2$-cell partition $\pi = \{\{1, 2, 3\}, \{4, 5\}\}$ of the $5$-node network in Example 4
(indexed in 0-based `Fin 5` as `{{0, 1, 2}, {3, 4}}`). -/
def example4Partition : NodePartition 5 2 where
  cell := ![{0, 1, 2}, {3, 4}]
  isNodePartition :=
    ⟨by decide, fun l p hne ↦ by fin_cases l <;> fin_cases p <;> first | contradiction | decide,
      by decide⟩

/-- Zero-eigenvalue agitation mode $y_3 = \frac{1}{\sqrt{6}}(1, -2, 1, 0, 0)^T$ in Example 4. -/
noncomputable def example4ZeroMode : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1 / Real.sqrt 6, -(2 / Real.sqrt 6), 1 / Real.sqrt 6, 0, 0]

theorem example4ZeroMode_def : example4ZeroMode =
    WithLp.toLp 2 ![1 / Real.sqrt 6, -(2 / Real.sqrt 6), 1 / Real.sqrt 6, 0, 0] := by rfl

/-- Concrete orthonormal complement modes
$y_4 = \frac{1}{\sqrt{2}}(1, 0, -1, 0, 0)^T$ and $y_5 = \frac{1}{\sqrt{2}}(0, 0, 0, 1, -1)^T$
spanning $\mathcal{V}^\perp$ in Example 4. -/
noncomputable def example4OrthModes : Fin 2 → EuclideanSpace ℝ (Fin 5) :=
  ![WithLp.toLp 2 ![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
    WithLp.toLp 2 ![0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]]

theorem example4OrthModes_def : example4OrthModes =
    ![WithLp.toLp 2 ![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
      WithLp.toLp 2 ![0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]] := by rfl

/-- All five orthonormal modes $(y_1, y_2, y_3, y_4, y_5)$ of Example 4. -/
noncomputable def example4Modes : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
  ![example4Partition.agitationMode 0, example4Partition.agitationMode 1,
    example4ZeroMode, example4OrthModes 0, example4OrthModes 1]

theorem example4Modes_def : example4Modes =
    ![example4Partition.agitationMode 0, example4Partition.agitationMode 1,
      example4ZeroMode, example4OrthModes 0, example4OrthModes 1] := by rfl

/-- The $3$-dimensional subspace $\mathcal{V} = \mathrm{span}\{y_1, y_2, y_3\}$ of Example 4. -/
noncomputable def example4Subspace : Submodule ℝ (EuclideanSpace ℝ (Fin 5)) :=
  podSubspace ![example4Partition.agitationMode 0, example4Partition.agitationMode 1,
    example4ZeroMode]

theorem example4Subspace_def : example4Subspace =
    podSubspace ![example4Partition.agitationMode 0, example4Partition.agitationMode 1,
      example4ZeroMode] := by rfl

/-- General parametric infection rate matrix of Example 4 for arbitrary complement basis modes
$(y_4, y_5)$ in $\mathcal{V}^\perp$ and coefficient matrices $M_1, M_2$:
$B = \begin{pmatrix} y_1 & y_2 \end{pmatrix} M_1 \begin{pmatrix} y_1^T \\ y_2^T \end{pmatrix}
+ \begin{pmatrix} y_4 & y_5 \end{pmatrix} M_2 \begin{pmatrix} y_4^T \\ y_5^T \end{pmatrix}$. -/
noncomputable def example4GeneralMatrix (yBot : Fin 2 → EuclideanSpace ℝ (Fin 5))
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  modeSubspaceMatrix example4Partition.agitationMode M₁ + modeSubspaceMatrix yBot M₂

theorem example4GeneralMatrix_def (yBot : Fin 2 → EuclideanSpace ℝ (Fin 5))
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    example4GeneralMatrix yBot M₁ M₂ =
      modeSubspaceMatrix example4Partition.agitationMode M₁ + modeSubspaceMatrix yBot M₂ := by
  rfl

/-- Concrete-orthogonal-modes infection rate matrix
$B = \begin{pmatrix} y_1 & y_2 \end{pmatrix} M_1 \begin{pmatrix} y_1^T \\ y_2^T \end{pmatrix}
+ \begin{pmatrix} y_4 & y_5 \end{pmatrix} M_2 \begin{pmatrix} y_4^T \\ y_5^T \end{pmatrix}$
constructed in Example 4. -/
noncomputable def example4Matrix (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  example4GeneralMatrix example4OrthModes M₁ M₂

theorem example4Matrix_def (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    example4Matrix M₁ M₂ = modeSubspaceMatrix example4Partition.agitationMode M₁ +
      modeSubspaceMatrix example4OrthModes M₂ := by rfl

/-- Cell-constant curing rate vector $S = \mathrm{diag}(\tilde{\delta}_1, \tilde{\delta}_1,
\tilde{\delta}_1, \tilde{\delta}_2, \tilde{\delta}_2)$ of Example 4. -/
def example4S_alt (δ₁ δ₂ : ℝ) : Fin 5 → ℝ := ![δ₁, δ₁, δ₁, δ₂, δ₂]

theorem example4S_alt_def (δ₁ δ₂ : ℝ) : example4S_alt δ₁ δ₂ = ![δ₁, δ₁, δ₁, δ₂, δ₂] := by rfl

/-- Heterogeneous curing rate vector $S = \mathrm{diag}(\tilde{\delta}_1, \tilde{\delta}_2,
\tilde{\delta}_1, \tilde{\delta}_3, \tilde{\delta}_3)$ of Example 4. -/
def example4S_het (δ₁ δ₂ δ₃ : ℝ) : Fin 5 → ℝ := ![δ₁, δ₂, δ₁, δ₃, δ₃]

theorem example4S_het_def (δ₁ δ₂ δ₃ : ℝ) :
    example4S_het δ₁ δ₂ δ₃ = ![δ₁, δ₂, δ₁, δ₃, δ₃] := by rfl

private theorem vec_eq_three {α : Type*} {a b c : α} (i : Fin 3) :
    (![a, b, c] : Fin 3 → α) i = if i = 0 then a else if i = 1 then b else c := by
  fin_cases i <;> rfl

private theorem vec_eq_five {α : Type*} {a b c d e : α} (i : Fin 5) :
    (![a, b, c, d, e] : Fin 5 → α) i =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e := by
  fin_cases i <;> rfl

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

private theorem inv_sqrt_three_sq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

private theorem inv_sqrt_six_sq : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

private theorem example4Partition_agitationMode_zero :
    example4Partition.agitationMode 0 =
      WithLp.toLp 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3, 0, 0] := by
  ext i; fin_cases i <;> simp [example4Partition]

private theorem example4Partition_agitationMode_one :
    example4Partition.agitationMode 1 =
      WithLp.toLp 2 ![0, 0, 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  ext i; fin_cases i <;> simp [example4Partition]

/-- All five modes $(y_1, y_2, y_3, y_4, y_5)$ of Example 4 form an orthonormal basis of
$\mathbb{R}^5$. -/
theorem orthonormal_example4Modes : Orthonormal ℝ example4Modes := by
  rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, example4Modes_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, example4Partition_agitationMode_zero, example4Partition_agitationMode_one,
      example4ZeroMode_def, example4OrthModes_def, PiLp.toLp_apply, RCLike.inner_apply,
      conj_trivial, vec_eq_five, ↓reduceIte, Fin.reduceEq] <;>
    ring_nf <;>
    norm_num [inv_sqrt_two_sq, inv_sqrt_three_sq, inv_sqrt_six_sq]

/-- Membership characterization of `example4Subspace`: $v \in \mathrm{span}\{y_1, y_2, y_3\}$
if and only if $v_0 = v_2$ and $v_3 = v_4$. -/
theorem mem_example4Subspace_iff (v : EuclideanSpace ℝ (Fin 5)) :
    v ∈ example4Subspace ↔ v 0 = v 2 ∧ v 3 = v 4 := by
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hne6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [example4Subspace_def, mem_podSubspace_iff_exists_podRecon]
  constructor
  · rintro ⟨c, rfl⟩
    have ha (i : Fin 5) : podRecon ![example4Partition.agitationMode 0,
        example4Partition.agitationMode 1, example4ZeroMode] c i =
        c 0 * (example4Partition.agitationMode 0) i +
        c 1 * (example4Partition.agitationMode 1) i + c 2 * example4ZeroMode i := by
      simp [podRecon_apply, Fin.sum_univ_three]
    rw [ha 0, ha 2, ha 3, ha 4, example4Partition_agitationMode_zero,
      example4Partition_agitationMode_one, example4ZeroMode_def]
    simp [vec_eq_five]
  · rintro ⟨h02, h34⟩
    refine ⟨![Real.sqrt 3 * (2 * v 0 + v 1) / 3, Real.sqrt 2 * v 3,
      Real.sqrt 6 * (v 0 - v 1) / 3], ?_⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, podRecon_apply,
        Fin.sum_univ_three, vec_eq_three, example4Partition_agitationMode_zero,
        example4Partition_agitationMode_one, example4ZeroMode_def, PiLp.toLp_apply, vec_eq_five,
        ↓reduceIte, Fin.reduceEq, ← h02, ← h34] <;>
      field_simp <;>
      ring

/-- The heterogeneous curing rate matrix `example4S_het δ₁ δ₂ δ₃` satisfies `NimfaAssumption1`
on `example4Subspace`. -/
theorem nimfaAssumption1_example4S_het (δ₁ δ₂ δ₃ : ℝ) :
    NimfaAssumption1 (example4S_het δ₁ δ₂ δ₃) example4Subspace := by
  rw [nimfaAssumption1_iff]; intro v hv
  rw [mem_example4Subspace_iff] at hv ⊢
  simp [toEuclideanLin_curingMatrix_apply, example4S_het_def, hv.1, hv.2]

/-- The cell-constant curing rate matrix `example4S_alt δ₁ δ₂` satisfies `NimfaAssumption1`
on `example4Subspace`. -/
theorem nimfaAssumption1_example4S_alt (δ₁ δ₂ : ℝ) :
    NimfaAssumption1 (example4S_alt δ₁ δ₂) example4Subspace := by
  have heq : example4S_alt δ₁ δ₂ = example4S_het δ₁ δ₁ δ₂ := by ext i; fin_cases i <;> rfl
  rw [heq]; exact nimfaAssumption1_example4S_het δ₁ δ₁ δ₂

/-- **Parametric Example 4 (arbitrary `yBot` in `example4Subspaceᗮ` and arbitrary `M₁, M₂`)**:
For any `yBot : Fin 2 → EuclideanSpace ℝ (Fin 5)` with `yBot k ∈ example4Subspaceᗮ` and any
`M₁, M₂`, the matrix `B = example4GeneralMatrix yBot M₁ M₂` makes `example4Subspace`
NIMFA-invariant under both `example4S_het` and `example4S_alt`, annihilates `example4ZeroMode`,
satisfies $\mathcal{V}_{\neq 0} \subseteq \mathcal{V}_{\pi_4}$, and admits `example4Partition`
as an equitable partition. -/
theorem isNimfaInvariantSubspace_example4_general {yBot : Fin 2 → EuclideanSpace ℝ (Fin 5)}
    (hyBot : ∀ k : Fin 2, yBot k ∈ example4Subspaceᗮ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (δ₁ δ₂ δ₃ : ℝ) :
    let B := example4GeneralMatrix yBot M₁ M₂
    IsNimfaInvariantSubspace (example4S_het δ₁ δ₂ δ₃) B example4Subspace ∧
      IsNimfaInvariantSubspace (example4S_alt δ₁ δ₂) B example4Subspace ∧
      example4ZeroMode ∈ invariantZeroSubspace B example4Subspace ∧
      invariantNonzeroSubspace B example4Subspace ≤ example4Partition.partitionSubspace ∧
      example4Partition.IsEquitable B := by
  intro B
  have hpart_le : example4Partition.partitionSubspace ≤ example4Subspace := by
    intro v hv
    rw [example4Partition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff] at hv
    rw [mem_example4Subspace_iff]
    exact ⟨hv 0 0 (by decide) 2 (by decide), hv 1 3 (by decide) 4 (by decide)⟩
  have hsub_orth_yBot : ∀ v ∈ example4Subspace, v ∈ (podSubspace yBot)ᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon yBot u).mp hu
    rw [podRecon_def, real_inner_comm, sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_smul_left, (Submodule.mem_orthogonal' example4Subspace _).mp (hyBot k) v hv,
      mul_zero]
  have hBv_mem : ∀ v ∈ example4Subspace,
      B.toEuclideanLin v ∈ example4Partition.partitionSubspace := by
    intro v hv
    have hbot0 : (modeSubspaceMatrix yBot M₂).toEuclideanLin v = 0 :=
      toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal yBot M₂ (hsub_orth_yBot v hv)
    have hBeq : B.toEuclideanLin v =
        (modeSubspaceMatrix example4Partition.agitationMode M₁).toEuclideanLin v := by
      simp [B, example4GeneralMatrix_def, map_add, hbot0]
    rw [hBeq, NodePartition.partitionSubspace_def]
    exact toEuclideanLin_modeSubspaceMatrix_mem_podSubspace example4Partition.agitationMode M₁ v
  have hinv_het_fn (a b c : ℝ) :
      IsNimfaInvariantSubspace (example4S_het a b c) B example4Subspace := by
    rw [isNimfaInvariantSubspace_iff]
    intro v hv
    have hv_coord := (mem_example4Subspace_iff v).mp hv
    have hBv_coord := (mem_example4Subspace_iff (B.toEuclideanLin v)).mp (hpart_le (hBv_mem v hv))
    have hB02 : (∑ j : Fin 5, B 0 j * v j) = ∑ j : Fin 5, B 2 j * v j := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hBv_coord.1
    have hB34 : (∑ j : Fin 5, B 3 j * v j) = ∑ j : Fin 5, B 4 j * v j := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hBv_coord.2
    rw [mem_example4Subspace_iff]
    constructor
    · simp only [nimfaField_apply, example4S_het_def, vec_eq_five, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, hv_coord.1, hB02]
    · simp only [nimfaField_apply, example4S_het_def, vec_eq_five, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, hv_coord.2, hB34]
  have hinv_alt : IsNimfaInvariantSubspace (example4S_alt δ₁ δ₂) B example4Subspace := by
    have heq : example4S_alt δ₁ δ₂ = example4S_het δ₁ δ₁ δ₂ := by ext i; fin_cases i <;> rfl
    rw [heq]
    exact hinv_het_fn δ₁ δ₁ δ₂
  have hz_mem_sub : example4ZeroMode ∈ example4Subspace :=
    (mem_example4Subspace_iff _).mpr (by simp [example4ZeroMode_def])
  have hz_mem_ker : example4ZeroMode ∈ invariantZeroSubspace B example4Subspace := by
    refine (mem_invariantZeroSubspace_iff B example4Subspace example4ZeroMode).mpr
      ⟨hz_mem_sub, ?_⟩
    have hz_orth_part : example4ZeroMode ∈ example4Partition.partitionSubspaceᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      rw [example4Partition.partitionSubspace_def] at hu
      obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon _ u).mp hu
      rw [PiLp.inner_apply, Fin.sum_univ_five]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, podRecon_apply, Fin.sum_univ_two,
        example4Partition_agitationMode_zero, example4Partition_agitationMode_one,
        example4ZeroMode_def, vec_eq_five, ↓reduceIte, Fin.reduceEq]
      ring
    have h1' : (modeSubspaceMatrix example4Partition.agitationMode M₁).toEuclideanLin
        example4ZeroMode = 0 := by
      rw [NodePartition.partitionSubspace_def] at hz_orth_part
      exact toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal _ M₁ hz_orth_part
    have h2' : (modeSubspaceMatrix yBot M₂).toEuclideanLin example4ZeroMode = 0 :=
      toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal yBot M₂
        (hsub_orth_yBot example4ZeroMode hz_mem_sub)
    simp [B, example4GeneralMatrix_def, map_add, h1', h2']
  have hnz_le : invariantNonzeroSubspace B example4Subspace ≤ example4Partition.partitionSubspace :=
    fun v hv ↦ by
    rw [mem_invariantNonzeroSubspace_iff, mem_example4Subspace_iff] at hv
    have horth := (Submodule.mem_orthogonal' _ v).mp hv.2 example4ZeroMode hz_mem_ker
    rw [PiLp.inner_apply, Fin.sum_univ_five] at horth
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, example4ZeroMode_def, vec_eq_five,
      ↓reduceIte, Fin.reduceEq, zero_mul, add_zero] at horth
    have hne6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hv01 : v 0 = v 1 := by
      have hlin : v 0 + v 2 - 2 * v 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination horth)).resolve_right (one_div_ne_zero hne6)
      linarith [hv.1.1]
    rw [example4Partition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
    intro l i hi j hj
    fin_cases l
    · have hci : ∀ a ∈ example4Partition.cell 0, v a = v 0 := fun a ha ↦ by
        fin_cases a <;> simp [example4Partition] at ha ⊢ <;> linarith [hv.1.1]
      exact (hci i hi).trans (hci j hj).symm
    · have hci : ∀ a ∈ example4Partition.cell 1, v a = v 3 := fun a ha ↦ by
        fin_cases a <;> simp [example4Partition] at ha ⊢; linarith [hv.1.2]
      exact (hci i hi).trans (hci j hj).symm
  have heq_part : example4Partition.IsEquitable B := by
    rw [NodePartition.isEquitable_iff]
    intro p l i hi j hj
    let ind_l : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 fun k : Fin 5 ↦ if k ∈ example4Partition.cell l then (1 : ℝ) else 0
    have hind_part : ind_l ∈ example4Partition.partitionSubspace := by
      rw [example4Partition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
      intro q a ha b hb; by_cases hql : q = l
      · subst hql; simp [ind_l, ha, hb]
      · have hna : a ∉ example4Partition.cell l := fun h ↦ Finset.disjoint_left.mp
          (example4Partition.pairwiseDisjoint (Set.mem_univ q) (Set.mem_univ l) hql) ha h
        have hnb : b ∉ example4Partition.cell l := fun h ↦ Finset.disjoint_left.mp
          (example4Partition.pairwiseDisjoint (Set.mem_univ q) (Set.mem_univ l) hql) hb h
        simp [ind_l, hna, hnb]
    have hBind : B.toEuclideanLin ind_l ∈ example4Partition.partitionSubspace :=
      hBv_mem ind_l (hpart_le hind_part)
    have hval := (example4Partition.isCellConstantVec_iff _).mp
      ((example4Partition.mem_partitionSubspace_iff _).mp hBind) p i hi j hj
    have hsum_eq (a : Fin 5) : B.toEuclideanLin ind_l a =
        ∑ k ∈ example4Partition.cell l, B a k := by
      simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, ind_l, mul_ite,
        mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext k; simp
    rw [hsum_eq i, hsum_eq j] at hval; exact hval
  exact ⟨hinv_het_fn δ₁ δ₂ δ₃, hinv_alt, hz_mem_ker, hnz_le, heq_part⟩

/-- **Parametric Example 4 (`example4Matrix M₁ M₂`)**: Under symmetric $M_1, M_2$ making
$B = \mathrm{example4Matrix}\, M_1\, M_2$ nonnegative and irreducible with $\delta_1, \delta_2,
\delta_3 > 0$, all four standing assumptions (`NimfaAssumption1`–`NimfaAssumption4`) hold for
both `example4S_het` and `example4S_alt`, `example4Subspace` is NIMFA-invariant,
`example4ZeroMode ∈ invariantZeroSubspace`, `invariantNonzeroSubspace ≤ example4Partition`, and
`example4Partition.IsEquitable B`. -/
theorem isNimfaInvariantSubspace_example4Matrix {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    (hnn : ∀ i j : Fin 5, 0 ≤ example4Matrix M₁ M₂ i j)
    (hirr : (example4Matrix M₁ M₂).IsIrreducible)
    {δ₁ δ₂ δ₃ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    let B := example4Matrix M₁ M₂
    NimfaAssumption1 (example4S_het δ₁ δ₂ δ₃) example4Subspace ∧
      NimfaAssumption1 (example4S_alt δ₁ δ₂) example4Subspace ∧
      NimfaAssumption2 example4Subspace ∧
      NimfaAssumption3 (example4S_het δ₁ δ₂ δ₃) B ∧
      NimfaAssumption3 (example4S_alt δ₁ δ₂) B ∧
      NimfaAssumption4 B ∧
      IsNimfaInvariantSubspace (example4S_het δ₁ δ₂ δ₃) B example4Subspace ∧
      IsNimfaInvariantSubspace (example4S_alt δ₁ δ₂) B example4Subspace ∧
      example4ZeroMode ∈ invariantZeroSubspace B example4Subspace ∧
      invariantNonzeroSubspace B example4Subspace ≤ example4Partition.partitionSubspace ∧
      example4Partition.IsEquitable B := by
  have hyBot : ∀ k : Fin 2, example4OrthModes k ∈ example4Subspaceᗮ := fun k ↦ by
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨hv02, hv34⟩ := (mem_example4Subspace_iff u).mp hu
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_five]
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, example4OrthModes_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, RCLike.inner_apply,
        conj_trivial, vec_eq_five, ↓reduceIte, Fin.reduceEq, ← hv02, ← hv34] <;>
      ring
  obtain ⟨hinv_het, hinv_alt, hz_ker, hnz_le, heq_part⟩ :=
    isNimfaInvariantSubspace_example4_general hyBot M₁ M₂ δ₁ δ₂ δ₃
  have hB_symm : (example4Matrix M₁ M₂).IsSymm :=
    Matrix.IsSymm.add (isSymm_modeSubspaceMatrix _ hM₁) (isSymm_modeSubspaceMatrix _ hM₂)
  refine ⟨nimfaAssumption1_example4S_het δ₁ δ₂ δ₃, nimfaAssumption1_example4S_alt δ₁ δ₂, ?_, ?_,
    ?_, (nimfaAssumption4_iff _).mpr ⟨hB_symm, hirr⟩, hinv_het, hinv_alt, hz_ker, hnz_le,
    heq_part⟩
  · exact (nimfaAssumption2_iff _).mpr
      ⟨allOnesVec 5, (mem_example4Subspace_iff _).mpr ⟨by simp, by simp⟩, fun _ ↦ by simp⟩
  · exact (nimfaAssumption3_iff _ _).mpr
      ⟨fun i ↦ by fin_cases i <;> first | exact hδ₁ | exact hδ₂ | exact hδ₃, hnn⟩
  · exact (nimfaAssumption3_iff _ _).mpr
      ⟨fun i ↦ by fin_cases i <;> first | exact hδ₁ | exact hδ₂, hnn⟩

private theorem mat_eq_two {α : Type*} {a b c d : α} (i j : Fin 2) :
    (![![a, b], ![c, d]] : Fin 2 → Fin 2 → α) i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Concrete integer infection rate matrix instantiating Example 4:
$M_1 = \begin{pmatrix} 6 & \sqrt{6} \\ \sqrt{6} & 4 \end{pmatrix}$ and
$M_2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$ yield the strictly positive integer matrix
$\begin{pmatrix} 3 & 2 & 1 & 1 & 1 \\ 2 & 2 & 2 & 1 & 1 \\ 1 & 2 & 3 & 1 & 1 \\
1 & 1 & 1 & 3 & 1 \\ 1 & 1 & 1 & 1 & 3 \end{pmatrix}$. -/
theorem example4Matrix_witness_eq :
    example4Matrix (Matrix.of ![![6, Real.sqrt 6], ![Real.sqrt 6, 4]])
      (Matrix.of ![![2, 0], ![0, 2]]) =
      Matrix.of ![![3, 2, 1, 1, 1], ![2, 2, 2, 1, 1], ![1, 2, 3, 1, 1],
        ![1, 1, 1, 3, 1], ![1, 1, 1, 1, 3]] := by
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hmul6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, example4Matrix_def,
      Matrix.add_apply, modeSubspaceMatrix_apply, Fin.sum_univ_two,
      example4Partition_agitationMode_zero, example4Partition_agitationMode_one,
      example4OrthModes_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      PiLp.toLp_apply, vec_eq_five, mat_eq_two, ↓reduceIte, Fin.reduceEq, hmul6] <;>
    field_simp <;>
    ring_nf <;>
    (try rw [hsq2]) <;>
    (try rw [hsq3]) <;>
    ring

/-- **Non-vacuity witness for Example 4 and Theorem 2**: The concrete $5$-node network with
$M_1 = \begin{pmatrix} 6 & \sqrt{6} \\ \sqrt{6} & 4 \end{pmatrix}$,
$M_2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$, and heterogeneous curing rates
$\delta = (1, 2, 1, 3, 3)$ satisfies all four standing assumptions, `IsNimfaInvariantSubspace`,
`HasNoOppositeNonzeroEigenvalues`, Hadamard closure of $\mathcal{V}_{\neq 0}$, and
$\mathcal{V}_{\neq 0} = \mathcal{V}_{\pi_4}$ with $\pi_4$ equitable for $B$. -/
theorem example4_nonvacuity_witness :
    let B := example4Matrix (Matrix.of ![![6, Real.sqrt 6], ![Real.sqrt 6, 4]])
      (Matrix.of ![![2, 0], ![0, 2]])
    let δ := example4S_het 1 2 3
    let V := example4Subspace
    NimfaAssumption1 δ V ∧ NimfaAssumption2 V ∧ NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
      IsNimfaInvariantSubspace δ B V ∧ HasNoOppositeNonzeroEigenvalues B V ∧
      invariantNonzeroSubspace B V = example4Partition.partitionSubspace ∧
      example4Partition.IsEquitable B ∧
      (∀ u ∈ invariantNonzeroSubspace B V, ∀ v ∈ invariantNonzeroSubspace B V,
        diagVecMul u v ∈ invariantNonzeroSubspace B V) := by
  let B := example4Matrix (Matrix.of ![![6, Real.sqrt 6], ![Real.sqrt 6, 4]])
    (Matrix.of ![![2, 0], ![0, 2]])
  let δ := example4S_het 1 2 3
  let V := example4Subspace
  have hBeq : B = Matrix.of ![![3, 2, 1, 1, 1], ![2, 2, 2, 1, 1], ![1, 2, 3, 1, 1],
      ![1, 1, 1, 3, 1], ![1, 1, 1, 1, 3]] := example4Matrix_witness_eq
  have hM₁_symm : (Matrix.of ![![(6 : ℝ), Real.sqrt 6], ![Real.sqrt 6, 4]]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM₂_symm : (Matrix.of ![![(2 : ℝ), 0], ![0, 2]]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnn : ∀ i j : Fin 5, 0 ≤ B i j := by
    rw [hBeq]; intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hirr : B.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; intro i j
    refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one, hBeq]; fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨h1, -, h2, h3, -, h4, hinv, -, hz_ker, hnz_le, heq_part⟩ :=
    isNimfaInvariantSubspace_example4Matrix hM₁_symm hM₂_symm hnn hirr
      (δ₁ := 1) (δ₂ := 2) (δ₃ := 3) zero_lt_one (by norm_num) (by norm_num)
  have hpsd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ((nimfaAssumption4_iff B).mp h4).1) fun x ↦ ?_
    rw [hBeq, dotProduct, Fin.sum_univ_five]
    simp only [Fin.isValue, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, vec_eq_five, ↓reduceIte, Fin.reduceEq]
    nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 3 - x 4), sq_nonneg (x 0 + x 1 + x 2),
      sq_nonneg (x 3 + x 4), sq_nonneg (x 0 + x 1 + x 2 + x 3 + x 4)]
  have hno := hasNoOppositeNonzeroEigenvalues_of_posSemidef (V := V) hpsd
  have hnz_eq : invariantNonzeroSubspace B V = example4Partition.partitionSubspace := by
    refine le_antisymm hnz_le fun v hv ↦ ?_
    rw [example4Partition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff] at hv
    have h01 := hv 0 0 (by decide) 1 (by decide)
    have h02 := hv 0 0 (by decide) 2 (by decide)
    have h34 := hv 1 3 (by decide) 4 (by decide)
    have hker_eq : invariantZeroSubspace B V =
        Submodule.span ℝ ({example4ZeroMode} : Set (EuclideanSpace ℝ (Fin 5))) := by
      apply le_antisymm
      · intro z hz
        rw [mem_invariantZeroSubspace_iff, mem_example4Subspace_iff] at hz
        have hrow (i : Fin 5) := congr_arg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) hz.2
        have h0 := hrow 0; have h3 := hrow 3
        simp only [hBeq, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, Fin.isValue, Matrix.of_apply, vec_eq_five, ↓reduceIte, Fin.reduceEq,
          PiLp.zero_apply] at h0 h3
        have hz3 : z 3 = 0 := by linarith [hz.1.1, hz.1.2]
        have hz1 : z 1 = -2 * z 0 := by linarith [hz.1.1, hz.1.2]
        have hne6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        rw [Submodule.mem_span_singleton]; refine ⟨Real.sqrt 6 * z 0, ?_⟩
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
            smul_eq_mul, example4ZeroMode_def, vec_eq_five, ↓reduceIte, Fin.reduceEq,
            ← hz.1.1, ← hz.1.2, hz3, hz1] <;> field_simp <;> ring
      · rw [Submodule.span_singleton_le_iff_mem]; exact hz_ker
    refine (mem_invariantNonzeroSubspace_iff B V v).mpr
      ⟨(mem_example4Subspace_iff v).mpr ⟨h02, h34⟩, ?_⟩
    rw [hker_eq, Submodule.mem_orthogonal']
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
      example4ZeroMode_def, vec_eq_five, ↓reduceIte, Fin.reduceEq, ← h01, ← h02, ← h34]
    ring
  have hclosed := diagVecMul_closed_of_eq_partitionSubspace example4Partition hnz_eq
  exact ⟨h1, h2, h3, h4, hinv, hno, hnz_eq, heq_part, hclosed⟩

end Papers.arxiv_2102_13151
