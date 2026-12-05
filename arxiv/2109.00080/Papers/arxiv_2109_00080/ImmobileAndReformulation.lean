module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kostyukova, Tatiana Tchemisova, "Face
   reduction and the immobile indices approaches to regularization of linear Copositive
   Programming problems", arXiv:2109.00080, https://arxiv.org/abs/2109.00080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00080.Defs
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Immobile Indices, Polytope Vertices, and Cone Reformulation

This module formalizes the immobile-index characterization and exact reformulation of linear
copositive programming problems under standard Lean axioms:

- **Lemma 1(i)** (`LinearCoP.hasSlater_iff_immobileIndices_eq_empty`): equivalence between the
  Slater condition and emptiness of the normalized immobile index set $T_{im}$.
- **Relative-interior characterization** (`LinearCoP.mem_intrinsicInterior_properties`,
  `LinearCoP.exists_mem_feasibleSet_quadForm_eq_zero_iff`): any point in the intrinsic interior of
  the feasible set $X$ witnesses $T_{im}$ and strict positivity of all non-identically-zero linear
  constraints $(\mathcal{A}(x)\tau)_k$.
- **Lemma 1(ii)** (`LinearCoP.immobileIndices_eq_empty_or_finite_union_isCompactPolyhedron`):
  $T_{im}$ is either empty or a finite union of compact convex polyhedra.
- **Polytope and vertex set $W$** (`LinearCoP.isPolytope_convexHull_immobileIndices`,
  `LinearCoP.immobileVertices`): $\mathrm{conv}\, T_{im}$ is a polytope whose extreme-point set
  $W$ is a finite subset of $T_{im}$ spanning $\mathrm{conv}\, T_{im}$.
- **Cones $\mathcal{K}_0(V)$, $\overline{\mathcal{K}}_0(V)$, and Theorem 1**
  (`coneK0`, `coneK0Bar`, `mem_omegaSet_of_forall_not_posSupport_subset`,
  `coneK0_le_copositiveCone`, `LinearCoP.theorem1_calX_eq_feasibleSet`,
  `LinearCoP.exists_slater_type_on_omegaSet`): exact feasibility equivalence
  $\mathcal{X}(V) = X$ and the Slater-type condition on $\Omega(W)$.

## Source correspondence

- Section 2 (`main.tex:298-336`): Lemma 1 (`LOK`), Theorem 1 (`L25-02-1`).
- Section 3.2 (`main.tex:409-535`): vertex set $W$ (Eq. (12)), Slater-type condition (Eq. (13)),
  cones $\mathcal{K}_0$ and $\overline{\mathcal{K}}_0$ with
  $\overline{\mathcal{K}}_0 \subseteq \mathcal{K}_0 \subseteq \mathcal{COP}^p$.
-/

public section

namespace Papers.arxiv_2109_00080

open Matrix ProperCone Set
open scoped BigOperators RealInnerProductSpace

variable {n p : ℕ}

/-! ### Helper Lemmas on Affine Combinations and Intrinsic Interior -/

private lemma eval_sum_smul {ι : Type*} (P : LinearCoP n p) (s : Finset ι) (w : ι → ℝ)
    (x : ι → Fin n → ℝ) (hw : ∑ j ∈ s, w j = 1) :
    P.eval (∑ j ∈ s, w j • x j) = ∑ j ∈ s, w j • P.eval (x j) := by
  simp only [LinearCoP.eval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← Finset.sum_smul, hw, one_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul ..

private lemma eval_one_add_sub_smul (P : LinearCoP n p) (xStar x : Fin n → ℝ) (ε : ℝ) :
    P.eval ((1 + ε) • xStar - ε • x) = (1 + ε) • P.eval xStar + (-ε) • P.eval x := by
  have hsub : (1 + ε) • xStar - ε • x = (1 + ε) • xStar + (-ε) • x := by
    simp [sub_eq_add_neg]
  rw [hsub]
  exact P.eval_add_smul xStar x (1 + ε) (-ε) (by ring)

private lemma quadForm_sum_matrix {ι : Type*} (s : Finset ι)
    (D : ι → Matrix.SymmFrobenius (Fin p)) (t : Fin p → ℝ) :
    quadForm (∑ j ∈ s, D j) t = ∑ j ∈ s, quadForm (D j) t := by
  simp [quadForm_eq_inner_outerSelf, sum_inner]

private lemma exists_pos_line_mem_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {xStar x : E} (hxStar : xStar ∈ intrinsicInterior ℝ s)
    (hx : x ∈ s) : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) • xStar - ε • x ∈ s := by
  rcases mem_intrinsicInterior.mp hxStar with ⟨xA, hxA, rfl⟩
  have hnhds : ((↑) : affineSpan ℝ s → E) ⁻¹' s ∈ nhds xA := mem_interior_iff_mem_nhds.mp hxA
  have hmem : ∀ ε : ℝ, (1 + ε) • (xA : E) - ε • x ∈ affineSpan ℝ s := fun ε ↦ by
    have hdir : ε • ((xA : E) -ᵥ x) ∈ (affineSpan ℝ s).direction :=
      Submodule.smul_mem _ ε (AffineSubspace.vsub_mem_direction xA.2 (subset_affineSpan ℝ s hx))
    have hpt := AffineSubspace.vadd_mem_of_mem_direction hdir xA.2
    have heq : ε • ((xA : E) -ᵥ x) +ᵥ (xA : E) = (1 + ε) • (xA : E) - ε • x := by
      simp only [vsub_eq_sub, vadd_eq_add, smul_sub, add_smul, one_smul]
      abel
    rwa [heq] at hpt
  let f : ℝ → affineSpan ℝ s := fun ε ↦ ⟨(1 + ε) • (xA : E) - ε • x, hmem ε⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (by fun_prop) hmem
  have hf0 : f 0 = xA := by ext; simp [f]
  have hpre : f ⁻¹' (((↑) : affineSpan ℝ s → E) ⁻¹' s) ∈ nhds (0 : ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (by rwa [hf0])
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

/-! ### Lemma 1(i): Slater Condition Equivalent to $T_{im} = \emptyset$ -/

/-- Lemma 1(i) (`LOK`, `main.tex:298-299`): for a feasible linear copositive problem, the Slater
condition holds if and only if the normalized immobile index set $T_{im}$ is empty. -/
theorem LinearCoP.hasSlater_iff_immobileIndices_eq_empty (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) : P.HasSlater ↔ P.immobileIndices = ∅ := by
  classical
  constructor
  · intro hS
    rcases P.hasSlater_iff.mp hS with ⟨xBar, hxBar⟩
    have hxBar_feas : xBar ∈ P.feasibleSet :=
      P.mem_feasibleSet_iff_forall_simplexSet.mpr fun t ht ↦ (hxBar t ht).le
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    rcases P.mem_immobileIndices_iff.mp ht with ⟨htT, htZero⟩
    linarith [hxBar t htT, htZero xBar hxBar_feas]
  · intro hEmpty
    rw [P.hasSlater_iff]
    rcases hX with ⟨x₀, hx₀⟩
    have hex : ∀ t ∈ simplexSet p, ∃ x ∈ P.feasibleSet, 0 < quadForm (P.eval x) t := fun t ht ↦ by
      have ht_not : t ∉ P.immobileIndices := by simp [hEmpty]
      rw [P.mem_immobileIndices_iff] at ht_not; push Not at ht_not
      rcases ht_not ht with ⟨x, hx, hne⟩
      exact ⟨x, hx, lt_of_le_of_ne ((P.mem_feasibleSet_iff_forall_simplexSet.mp hx) t ht)
        (Ne.symm hne)⟩
    let xOf : (Fin p → ℝ) → Fin n → ℝ :=
      fun t ↦ if ht : t ∈ simplexSet p then (hex t ht).choose else x₀
    have hxOf_mem : ∀ t, xOf t ∈ P.feasibleSet := fun t ↦ by
      dsimp [xOf]; split_ifs with ht
      · exact (hex t ht).choose_spec.1
      · exact hx₀
    let U : (Fin p → ℝ) → Set (Fin p → ℝ) := fun t ↦ {s | 0 < quadForm (P.eval (xOf t)) s}
    have hU_open : ∀ t ∈ simplexSet p, IsOpen (U t) := fun t _ ↦
      isOpen_lt continuous_const (continuous_quadForm (P.eval (xOf t)))
    have hcover : simplexSet p ⊆ ⋃ t ∈ simplexSet p, U t := fun t ht ↦
      Set.mem_biUnion ht (by simp only [U, xOf, ht, ↓reduceDIte]; exact (hex t ht).choose_spec.2)
    rcases (isCompact_simplexSet p).elim_finite_subcover_image hU_open hcover with
      ⟨F, _, hFfin, hFcov⟩
    let Ffin : Finset (Fin p → ℝ) := hFfin.toFinset
    by_cases hFne : Ffin.Nonempty
    · have hm_pos : (0 : ℝ) < (Ffin.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      let w : (Fin p → ℝ) → ℝ := fun _ ↦ (Ffin.card : ℝ)⁻¹
      have hw_sum : ∑ t ∈ Ffin, w t = 1 := by simp [w, hm_pos.ne']
      refine ⟨∑ t ∈ Ffin, w t • xOf t, fun s hs ↦ ?_⟩
      rw [eval_sum_smul P Ffin w xOf hw_sum, quadForm_sum_matrix]
      rcases Set.mem_iUnion₂.mp (hFcov hs) with ⟨t₀, ht₀F, hsU⟩
      refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨t₀, hFfin.mem_toFinset.mpr ht₀F, ?_⟩
      · rw [quadForm_smul_matrix]
        exact mul_nonneg (inv_nonneg.mpr hm_pos.le)
          ((P.mem_feasibleSet_iff_forall_simplexSet.mp (hxOf_mem t)) s hs)
      · rw [quadForm_smul_matrix]; exact mul_pos (inv_pos.mpr hm_pos) hsU
    · refine ⟨x₀, fun s hs ↦ ?_⟩
      rcases Set.mem_iUnion₂.mp (hFcov hs) with ⟨t₀, ht₀F, _⟩
      exact (hFne ⟨t₀, hFfin.mem_toFinset.mpr ht₀F⟩).elim

/-! ### Relative-Interior Characterization of $T_{im}$ and Active Constraints -/

/-- Any point $x^\star \in \mathrm{relint}\, X$ lies in $X$, characterizes the immobile index set
via $t^\top \mathcal{A}(x^\star) t = 0$, and makes every linear constraint
$(\mathcal{A}(x)\tau)_k$ strictly positive whenever some feasible point makes it positive. -/
theorem LinearCoP.mem_intrinsicInterior_properties (P : LinearCoP n p) {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ intrinsicInterior ℝ P.feasibleSet) :
    xStar ∈ P.feasibleSet ∧
    (∀ t ∈ simplexSet p, t ∈ P.immobileIndices ↔ quadForm (P.eval xStar) t = 0) ∧
    (∀ τ ∈ P.immobileIndices, ∀ k : Fin p,
      (∃ x ∈ P.feasibleSet, 0 < ((P.eval x).toMatrix.mulVec τ) k) →
        0 < ((P.eval xStar).toMatrix.mulVec τ) k) := by
  have hxStar_mem : xStar ∈ P.feasibleSet := intrinsicInterior_subset hxStar
  refine ⟨hxStar_mem, fun t ht ↦ ⟨fun htim ↦ (P.mem_immobileIndices_iff.mp htim).2 xStar hxStar_mem,
    fun hq0 ↦ P.mem_immobileIndices_iff.mpr ⟨ht, fun x hx ↦ ?_⟩⟩, fun τ hτ k ⟨x, hx, hpos⟩ ↦ ?_⟩
  · rcases exists_pos_line_mem_of_mem_intrinsicInterior hxStar hx with ⟨ε, hε, hz⟩
    have hqz := (P.mem_feasibleSet_iff_forall_simplexSet.mp hz) t ht
    rw [eval_one_add_sub_smul, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix,
      hq0] at hqz
    have hqx := (P.mem_feasibleSet_iff_forall_simplexSet.mp hx) t ht
    nlinarith
  · rcases P.mem_immobileIndices_iff.mp hτ with ⟨hτT, hτZero⟩
    have hτnn : ∀ j, 0 ≤ τ j := (mem_simplexSet_iff.mp hτT).1
    have hge_star := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero
      (P.mem_feasibleSet_iff.mp hxStar_mem) hτnn (hτZero xStar hxStar_mem)).1 k
    rcases exists_pos_line_mem_of_mem_intrinsicInterior hxStar hx with ⟨ε, hε, hz⟩
    have hge_z := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero
      (P.mem_feasibleSet_iff.mp hz) hτnn (hτZero _ hz)).1 k
    rw [eval_one_add_sub_smul, map_add, map_smul, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec] at hge_z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hge_z
    nlinarith

/-- Existence of a feasible witness $x^\star \in X$ characterizing $T_{im}$ by the single equation
$t^\top \mathcal{A}(x^\star) t = 0$. -/
theorem LinearCoP.exists_mem_feasibleSet_quadForm_eq_zero_iff (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) :
    ∃ xStar ∈ P.feasibleSet,
      ∀ t ∈ simplexSet p, t ∈ P.immobileIndices ↔ quadForm (P.eval xStar) t = 0 := by
  rcases (intrinsicInterior_nonempty P.convex_feasibleSet).mpr hX with ⟨xStar, hxStar⟩
  rcases P.mem_intrinsicInterior_properties hxStar with ⟨hxStar_mem, hiff, _⟩
  exact ⟨xStar, hxStar_mem, hiff⟩

/-! ### Lemma 1(ii): $T_{im}$ is Empty or a Finite Union of Compact Polyhedra -/

private noncomputable def coordCLM (k : Fin p) : StrongDual ℝ (Fin p → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k

private noncomputable def sumCLM (p : ℕ) : StrongDual ℝ (Fin p → ℝ) :=
  ∑ k : Fin p, coordCLM k

private noncomputable def rowCLM (D : Matrix.SymmFrobenius (Fin p)) (k : Fin p) :
    StrongDual ℝ (Fin p → ℝ) :=
  ∑ j : Fin p, D.toMatrix k j • coordCLM j

private lemma coordCLM_apply (k : Fin p) (v : Fin p → ℝ) : coordCLM k v = v k := rfl

private lemma sumCLM_apply (v : Fin p → ℝ) : sumCLM p v = ∑ k : Fin p, v k := by
  simp [sumCLM, coordCLM]

private lemma rowCLM_apply (D : Matrix.SymmFrobenius (Fin p)) (k : Fin p) (v : Fin p → ℝ) :
    rowCLM D k v = (D.toMatrix.mulVec v) k := by
  simp [rowCLM, coordCLM, Matrix.mulVec, dotProduct]

private def supportFaceSet (D : Matrix.SymmFrobenius (Fin p)) (I : Finset (Fin p)) :
    Set (Fin p → ℝ) :=
  {v ∈ simplexSet p | (∀ k ∉ I, v k = 0) ∧ (∀ k ∈ I, (D.toMatrix.mulVec v) k = 0)}

private lemma isCompactPolyhedron_supportFaceSet (D : Matrix.SymmFrobenius (Fin p))
    (I : Finset (Fin p)) (hne : (supportFaceSet D I).Nonempty) :
    Convex.IsCompactPolyhedron (supportFaceSet D I) := by
  classical
  rw [Convex.isCompactPolyhedron_iff_exists_halfspace]
  have hclosed1 : IsClosed {v : Fin p → ℝ | ∀ k ∉ I, v k = 0} := by
    have heq : {v : Fin p → ℝ | ∀ k ∉ I, v k = 0} =
        ⋂ k ∈ {k : Fin p | k ∉ I}, {v : Fin p → ℝ | v k = 0} := by ext v; simp
    rw [heq]; exact isClosed_biInter fun k _ ↦ isClosed_eq (continuous_apply k) continuous_const
  have hclosed2 : IsClosed {v : Fin p → ℝ | ∀ k ∈ I, (D.toMatrix.mulVec v) k = 0} := by
    have heq : {v : Fin p → ℝ | ∀ k ∈ I, (D.toMatrix.mulVec v) k = 0} =
        ⋂ k ∈ (I : Set (Fin p)), {v : Fin p → ℝ | rowCLM D k v = 0} := by
      ext v; simp [rowCLM_apply]
    rw [heq]
    exact isClosed_biInter fun k _ ↦ isClosed_eq (rowCLM D k).continuous continuous_const
  let block : Fin p → List (StrongDual ℝ (Fin p → ℝ) × ℝ) := fun k ↦
    (-coordCLM k, (0 : ℝ)) ::
      if k ∈ I then [(rowCLM D k, (0 : ℝ)), (-rowCLM D k, (0 : ℝ))]
      else [(coordCLM k, (0 : ℝ))]
  let L : List (StrongDual ℝ (Fin p → ℝ) × ℝ) :=
    ((List.finRange p).flatMap block) ++ [(sumCLM p, (1 : ℝ)), (-sumCLM p, (-1 : ℝ))]
  refine ⟨hne, (isCompact_simplexSet p).inter_right (hclosed1.inter hclosed2),
    L.length, fun i ↦ (L[i]).1, fun i ↦ (L[i]).2, ?_⟩
  ext v
  rw [Set.mem_iInter]
  simp only [ContinuousLinearMap.mem_supportingHalfspace_iff]
  have hforall : (∀ i : Fin L.length, (L[i]).1 v ≤ (L[i]).2) ↔ ∀ a ∈ L, a.1 v ≤ a.2 :=
    ⟨fun h a ha ↦ by rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩; exact h ⟨idx, hidx⟩,
     fun h i ↦ h L[i] (List.getElem_mem i.isLt)⟩
  rw [hforall]
  constructor
  · intro hv a ha
    rcases mem_simplexSet_iff.mp hv.1 with ⟨hv_nn, hv_sum⟩
    simp only [L, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ⟨k, hbk⟩ | (rfl | rfl)
    · dsimp [block] at hbk
      split_ifs at hbk with hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk
        rcases hbk with rfl | rfl | rfl
        · simp only [neg_apply, coordCLM_apply]; linarith [hv_nn k]
        · simp only [rowCLM_apply]; linarith [hv.2.2 k hk]
        · simp only [neg_apply, rowCLM_apply]; linarith [hv.2.2 k hk]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk
        rcases hbk with rfl | rfl
        · simp only [neg_apply, coordCLM_apply]; linarith [hv_nn k]
        · simp only [coordCLM_apply]; linarith [hv.2.1 k hk]
    · simp only [sumCLM_apply]; linarith
    · simp only [neg_apply, sumCLM_apply]; linarith
  · intro h
    have hblock : ∀ k : Fin p, ∀ a ∈ block k, a.1 v ≤ a.2 := fun k a ha ↦
      h a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ha⟩))
    have hv_nn : ∀ k : Fin p, 0 ≤ v k := fun k ↦ by
      have h1 := hblock k (-coordCLM k, 0) (by simp [block])
      simp only [neg_apply, coordCLM_apply] at h1; linarith
    have hv_sum : ∑ k : Fin p, v k = 1 := by
      have h1 := h (sumCLM p, 1) (List.mem_append_right _ (by simp))
      have h2 := h (-sumCLM p, -1) (List.mem_append_right _ (by simp))
      simp only [neg_apply, sumCLM_apply] at h1 h2; linarith
    refine ⟨mem_simplexSet_iff.mpr ⟨hv_nn, hv_sum⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := hblock k (coordCLM k, 0) (by simp [block, hk])
      simp only [coordCLM_apply] at h1; linarith [hv_nn k]
    · have h1 := hblock k (rowCLM D k, 0) (by simp [block, hk])
      have h2 := hblock k (-rowCLM D k, 0) (by simp [block, hk])
      simp only [neg_apply, rowCLM_apply] at h1 h2; linarith

/-- Lemma 1(ii) (`LOK`, `main.tex:299-300`): for a feasible linear copositive problem, the
normalized immobile index set $T_{im}$ is either empty or a finite union of compact convex
polyhedra. -/
theorem LinearCoP.immobileIndices_eq_empty_or_finite_union_isCompactPolyhedron (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) :
    P.immobileIndices = ∅ ∨
    ∃ (S : Finset (Set (Fin p → ℝ))),
      (∀ Q ∈ S, Convex.IsCompactPolyhedron Q) ∧ P.immobileIndices = ⋃ Q ∈ S, Q := by
  classical
  by_cases hEmpty : P.immobileIndices = ∅
  · exact Or.inl hEmpty
  · right
    rcases P.exists_mem_feasibleSet_quadForm_eq_zero_iff hX with ⟨xStar, hxStar, hiff⟩
    set D := P.eval xStar
    have hD : D ∈ copositiveCone (Fin p) := P.mem_feasibleSet_iff.mp hxStar
    have hsub : ∀ I : Finset (Fin p), supportFaceSet D I ⊆ P.immobileIndices := fun I v hv ↦ by
      rw [hiff v hv.1, quadForm_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ I
      · rw [hv.2.2 k hk, mul_zero]
      · rw [hv.2.1 k hk, zero_mul]
    let S : Finset (Set (Fin p → ℝ)) :=
      (Finset.univ.filter fun I : Finset (Fin p) ↦ (supportFaceSet D I).Nonempty).image
        (supportFaceSet D)
    refine ⟨S, fun Q hQ ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hQ with ⟨I, hI, rfl⟩
      exact isCompactPolyhedron_supportFaceSet D I (Finset.mem_filter.mp hI).2
    · ext t; simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro ht
        have htT : t ∈ simplexSet p := (P.mem_immobileIndices_iff.mp ht).1
        have htnn : ∀ k, 0 ≤ t k := (mem_simplexSet_iff.mp htT).1
        have hDt := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hD htnn ((hiff t htT).mp ht)).2
        have ht_mem : t ∈ supportFaceSet D (posSupport t) :=
          ⟨htT, fun k hk ↦ le_antisymm (not_lt.mp (by simpa using hk)) (htnn k), hDt⟩
        exact ⟨supportFaceSet D (posSupport t),
          Finset.mem_image.mpr ⟨posSupport t,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht_mem⟩⟩, rfl⟩, ht_mem⟩
      · rintro ⟨Q, hQ, htQ⟩
        rcases Finset.mem_image.mp hQ with ⟨I, _, rfl⟩
        exact hsub I htQ

/-! ### Polytope $\mathrm{conv}\, T_{im}$ and Vertex Set $W$ (Eq. (12)) -/

/-- The convex hull $\mathrm{conv}\, T_{im}$ is a polytope for every feasible problem. -/
theorem LinearCoP.isPolytope_convexHull_immobileIndices (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) : Convex.IsPolytope (convexHull ℝ P.immobileIndices) := by
  classical
  rcases P.immobileIndices_eq_empty_or_finite_union_isCompactPolyhedron hX with
    hEmpty | ⟨S, hS, hUnion⟩
  · rw [hEmpty, convexHull_empty]; exact Convex.isPolytope_empty
  · have hexFin : ∀ Q ∈ S, ∃ F : Finset (Fin p → ℝ), convexHull ℝ (F : Set (Fin p → ℝ)) = Q :=
      fun Q hQ ↦ Convex.isPolytope_iff.mp
        (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp (hS Q hQ)).2
    let FOf : Set (Fin p → ℝ) → Finset (Fin p → ℝ) :=
      fun Q ↦ if hQ : Q ∈ S then (hexFin Q hQ).choose else ∅
    have hFOf : ∀ Q ∈ S, convexHull ℝ (FOf Q : Set (Fin p → ℝ)) = Q := fun Q hQ ↦ by
      simp only [FOf, hQ, ↓reduceDIte]; exact (hexFin Q hQ).choose_spec
    let W₀ : Finset (Fin p → ℝ) := S.biUnion FOf
    refine Convex.isPolytope_iff.mpr ⟨W₀, le_antisymm ?_ ?_⟩
    · refine convexHull_mono fun v hv ↦ ?_
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hv) with ⟨Q, hQ, hvQ⟩
      rw [hUnion]; refine Set.mem_iUnion₂.mpr ⟨Q, hQ, ?_⟩
      rw [← hFOf Q hQ]
      exact subset_convexHull ℝ (FOf Q : Set (Fin p → ℝ)) (Finset.mem_coe.mpr hvQ)
    · refine convexHull_min (fun v hv ↦ ?_) (convex_convexHull ℝ (W₀ : Set (Fin p → ℝ)))
      rw [hUnion] at hv
      rcases Set.mem_iUnion₂.mp hv with ⟨Q, hQ, hvQ⟩
      rw [← hFOf Q hQ] at hvQ
      exact convexHull_mono (fun w hw ↦
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_coe.mp hw⟩)) hvQ

/-- When $T_{im} \neq \emptyset$, $\mathrm{conv}\, T_{im}$ is a compact convex polyhedron. -/
theorem LinearCoP.isCompactPolyhedron_convexHull_immobileIndices (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) (hTim : P.immobileIndices.Nonempty) :
    Convex.IsCompactPolyhedron (convexHull ℝ P.immobileIndices) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨hTim.convexHull, P.isPolytope_convexHull_immobileIndices hX⟩

/-- The finite set $W$ of vertices (extreme points) of $\mathrm{conv}\, T_{im}$ (Eq. (12),
`main.tex:409-410`). Defaults to `∅` when the extreme-point set is not finite. -/
noncomputable def LinearCoP.immobileVertices (P : LinearCoP n p) : Finset (Fin p → ℝ) := by
  classical
  exact if h : ((convexHull ℝ P.immobileIndices).extremePoints ℝ).Finite then h.toFinset else ∅

/-- Definitional expansion of `LinearCoP.immobileVertices`. -/
lemma LinearCoP.immobileVertices_def (P : LinearCoP n p) :
    P.immobileVertices = by
      classical
      exact if h : ((convexHull ℝ P.immobileIndices).extremePoints ℝ).Finite then
        h.toFinset else ∅ := by rfl

/-- Membership characterization of $W = \mathrm{ext}(\mathrm{conv}\, T_{im})$ for any feasible
problem. -/
theorem LinearCoP.mem_immobileVertices_iff (P : LinearCoP n p) (hX : P.feasibleSet.Nonempty)
    {t : Fin p → ℝ} :
    t ∈ P.immobileVertices ↔ t ∈ (convexHull ℝ P.immobileIndices).extremePoints ℝ := by
  classical
  have hfin := (P.isPolytope_convexHull_immobileIndices hX).extremePoints_finite
  simp only [LinearCoP.immobileVertices_def, hfin, ↓reduceDIte, Set.Finite.mem_toFinset]

/-- Every vertex $t \in W$ of $\mathrm{conv}\, T_{im}$ belongs to $T_{im}$. -/
theorem LinearCoP.immobileVertices_subset_immobileIndices (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) : ∀ t ∈ P.immobileVertices, t ∈ P.immobileIndices :=
  fun _ ht ↦ extremePoints_convexHull_subset ((P.mem_immobileVertices_iff hX).mp ht)

/-- The convex hull of the vertex set $W$ coincides with $\mathrm{conv}\, T_{im}$. -/
theorem LinearCoP.convexHull_immobileVertices_eq (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) :
    convexHull ℝ (P.immobileVertices : Set (Fin p → ℝ)) = convexHull ℝ P.immobileIndices := by
  have hset : (P.immobileVertices : Set (Fin p → ℝ)) =
      (convexHull ℝ P.immobileIndices).extremePoints ℝ := Set.ext fun _ ↦
    P.mem_immobileVertices_iff hX
  rw [hset]
  exact ((P.isPolytope_convexHull_immobileIndices hX).convexHull_extremePoints).symm

/-- When $T_{im} \neq \emptyset$, the vertex set $W$ is nonempty (Eq. (12)). -/
theorem LinearCoP.immobileVertices_nonempty (P : LinearCoP n p) (hX : P.feasibleSet.Nonempty)
    (hTim : P.immobileIndices.Nonempty) : P.immobileVertices.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hconv : convexHull ℝ P.immobileIndices = ∅ := by
    rw [← P.convexHull_immobileVertices_eq hX, hemp, Finset.coe_empty, convexHull_empty]
  exact hTim.convexHull.ne_empty hconv

/-! ### Cones $\mathcal{K}_0(V)$ and $\overline{\mathcal{K}}_0(V)$ and Theorem 1 -/

private lemma continuous_quadForm_matrix (t : Fin p → ℝ) :
    Continuous (fun D : Matrix.SymmFrobenius (Fin p) ↦ quadForm D t) := by
  have heq : (fun D : Matrix.SymmFrobenius (Fin p) ↦ quadForm D t) =
      fun D ↦ inner ℝ D (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) :=
    funext fun D ↦ quadForm_eq_inner_outerSelf D t
  rw [heq]; exact continuous_id.inner continuous_const

private lemma continuous_mulVec_apply_matrix (τ : Fin p → ℝ) (k : Fin p) :
    Continuous (fun D : Matrix.SymmFrobenius (Fin p) ↦ (D.toMatrix.mulVec τ) k) := by
  have hEntry : ∀ j : Fin p, Continuous (fun D : Matrix.SymmFrobenius (Fin p) ↦ D.toMatrix k j) :=
    fun j ↦ ((continuous_apply j).comp (continuous_apply k)).comp
      Matrix.SymmFrobenius.continuous_toMatrix
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma isClosed_quadForm_omega (V : Finset (Fin p → ℝ)) :
    IsClosed {D : Matrix.SymmFrobenius (Fin p) | ∀ t ∈ omegaSet V, 0 ≤ quadForm D t} := by
  have h : {D : Matrix.SymmFrobenius (Fin p) | ∀ t ∈ omegaSet V, 0 ≤ quadForm D t} =
      ⋂ t ∈ omegaSet V, {D : Matrix.SymmFrobenius (Fin p) | 0 ≤ quadForm D t} := by ext D; simp
  rw [h]
  exact isClosed_biInter fun t _ ↦ isClosed_le continuous_const (continuous_quadForm_matrix t)

/-- The cone $\mathcal{K}_0(V) := \{D \in \mathcal{S}(p) : t^\top D t \ge 0 \ \forall t \in
\Omega(V),\ D \tau \ge 0 \ \forall \tau \in V\}$ (`main.tex:470`). -/
noncomputable def coneK0 (V : Finset (Fin p → ℝ)) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin p)) where
  carrier :=
    {D | (∀ t ∈ omegaSet V, 0 ≤ quadForm D t) ∧
         (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec τ) k)}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨fun t ht ↦ by rw [quadForm_add_matrix]; exact add_nonneg (h₁.1 t ht) (h₂.1 t ht),
     fun τ hτ k ↦ by
       rw [map_add, Matrix.add_mulVec, Pi.add_apply]
       exact add_nonneg (h₁.2 τ hτ k) (h₂.2 τ hτ k)⟩
  zero_mem' := ⟨fun _ _ ↦ by simp [quadForm_def], fun _ _ _ ↦ by simp⟩
  smul_mem' c {D} hD :=
    ⟨fun t ht ↦ by
       change 0 ≤ quadForm ((c : ℝ) • D) t
       rw [quadForm_smul_matrix]; exact mul_nonneg c.2 (hD.1 t ht),
     fun τ hτ k ↦ by
       change 0 ≤ (((c : ℝ) • D).toMatrix.mulVec τ) k
       rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
       exact mul_nonneg c.2 (hD.2 τ hτ k)⟩
  isClosed' := by
    have h2 : IsClosed {D : Matrix.SymmFrobenius (Fin p) |
        ∀ τ ∈ V, ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec τ) k} := by
      have heq : {D : Matrix.SymmFrobenius (Fin p) |
          ∀ τ ∈ V, ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec τ) k} =
          ⋂ τ ∈ (V : Set (Fin p → ℝ)), ⋂ k : Fin p, {D | 0 ≤ (D.toMatrix.mulVec τ) k} := by
        ext D; simp
      rw [heq]
      exact isClosed_biInter fun τ _ ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (continuous_mulVec_apply_matrix τ k)
    exact (isClosed_quadForm_omega V).inter h2

/-- Definitional carrier equality for `coneK0`. -/
lemma coneK0_def (V : Finset (Fin p → ℝ)) :
    (coneK0 V : Set (Matrix.SymmFrobenius (Fin p))) =
      {D | (∀ t ∈ omegaSet V, 0 ≤ quadForm D t) ∧
           (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec τ) k)} := by rfl

/-- Membership characterization for `coneK0`. -/
@[simp]
lemma mem_coneK0_iff {V : Finset (Fin p → ℝ)} {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ coneK0 V ↔
      (∀ t ∈ omegaSet V, 0 ≤ quadForm D t) ∧
      (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec τ) k) := by rfl

/-- The sharpened cone $\overline{\mathcal{K}}_0(V) := \{D \in \mathcal{S}(p) : t^\top D t \ge 0
\ \forall t \in \Omega(V),\ (D\tau)_k = 0 \ \forall k \in P_+(\tau),\ (D\tau)_k \ge 0 \ \forall k
\in P_0(\tau),\ \forall \tau \in V\}$ (`main.tex:528-529`). -/
noncomputable def coneK0Bar (V : Finset (Fin p → ℝ)) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin p)) where
  carrier :=
    {D | (∀ t ∈ omegaSet V, 0 ≤ quadForm D t) ∧
         (∀ τ ∈ V, (∀ k ∈ posSupport τ, (D.toMatrix.mulVec τ) k = 0) ∧
                   (∀ k ∈ zeroSupport τ, 0 ≤ (D.toMatrix.mulVec τ) k))}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨fun t ht ↦ by rw [quadForm_add_matrix]; exact add_nonneg (h₁.1 t ht) (h₂.1 t ht),
     fun τ hτ ↦
       ⟨fun k hk ↦ by
          rw [map_add, Matrix.add_mulVec, Pi.add_apply, (h₁.2 τ hτ).1 k hk, (h₂.2 τ hτ).1 k hk,
            add_zero],
        fun k hk ↦ by
          rw [map_add, Matrix.add_mulVec, Pi.add_apply]
          exact add_nonneg ((h₁.2 τ hτ).2 k hk) ((h₂.2 τ hτ).2 k hk)⟩⟩
  zero_mem' :=
    ⟨fun _ _ ↦ by simp [quadForm_def], fun _ _ ↦ ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  smul_mem' c {D} hD :=
    ⟨fun t ht ↦ by
       change 0 ≤ quadForm ((c : ℝ) • D) t
       rw [quadForm_smul_matrix]; exact mul_nonneg c.2 (hD.1 t ht),
     fun τ hτ ↦
       ⟨fun k hk ↦ by
          change (((c : ℝ) • D).toMatrix.mulVec τ) k = 0
          rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, (hD.2 τ hτ).1 k hk,
            mul_zero],
        fun k hk ↦ by
          change 0 ≤ (((c : ℝ) • D).toMatrix.mulVec τ) k
          rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg c.2 ((hD.2 τ hτ).2 k hk)⟩⟩
  isClosed' := by
    have h2 : IsClosed {D : Matrix.SymmFrobenius (Fin p) |
        ∀ τ ∈ V, (∀ k ∈ posSupport τ, (D.toMatrix.mulVec τ) k = 0) ∧
                 (∀ k ∈ zeroSupport τ, 0 ≤ (D.toMatrix.mulVec τ) k)} := by
      have heq : {D : Matrix.SymmFrobenius (Fin p) |
          ∀ τ ∈ V, (∀ k ∈ posSupport τ, (D.toMatrix.mulVec τ) k = 0) ∧
                   (∀ k ∈ zeroSupport τ, 0 ≤ (D.toMatrix.mulVec τ) k)} =
          ⋂ τ ∈ (V : Set (Fin p → ℝ)),
            ((⋂ k ∈ (posSupport τ : Set (Fin p)), {D | (D.toMatrix.mulVec τ) k = 0}) ∩
             (⋂ k ∈ (zeroSupport τ : Set (Fin p)), {D | 0 ≤ (D.toMatrix.mulVec τ) k})) := by
        ext D; simp
      rw [heq]
      refine isClosed_biInter fun τ _ ↦ IsClosed.inter ?_ ?_
      · exact isClosed_biInter fun k _ ↦
          isClosed_eq (continuous_mulVec_apply_matrix τ k) continuous_const
      · exact isClosed_biInter fun k _ ↦
          isClosed_le continuous_const (continuous_mulVec_apply_matrix τ k)
    exact (isClosed_quadForm_omega V).inter h2

/-- Definitional carrier equality for `coneK0Bar`. -/
lemma coneK0Bar_def (V : Finset (Fin p → ℝ)) :
    (coneK0Bar V : Set (Matrix.SymmFrobenius (Fin p))) =
      {D | (∀ t ∈ omegaSet V, 0 ≤ quadForm D t) ∧
           (∀ τ ∈ V, (∀ k ∈ posSupport τ, (D.toMatrix.mulVec τ) k = 0) ∧
                     (∀ k ∈ zeroSupport τ, 0 ≤ (D.toMatrix.mulVec τ) k))} := by rfl

/-- Membership characterization for `coneK0Bar`. -/
@[simp]
lemma mem_coneK0Bar_iff {V : Finset (Fin p → ℝ)} {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ coneK0Bar V ↔
      (∀ t ∈ omegaSet V, 0 ≤ quadForm D t) ∧
      (∀ τ ∈ V, (∀ k ∈ posSupport τ, (D.toMatrix.mulVec τ) k = 0) ∧
                (∀ k ∈ zeroSupport τ, 0 ≤ (D.toMatrix.mulVec τ) k)) := by rfl

/-- Inclusion $\overline{\mathcal{K}}_0(V) \subseteq \mathcal{K}_0(V)$ (`main.tex:535`). -/
theorem coneK0Bar_le_coneK0 (V : Finset (Fin p → ℝ)) : coneK0Bar V ≤ coneK0 V := by
  intro D hD
  rw [mem_coneK0Bar_iff] at hD
  refine ⟨hD.1, fun τ hτ k ↦ ?_⟩
  by_cases hk : k ∈ posSupport τ
  · rw [(hD.2 τ hτ).1 k hk]
  · refine (hD.2 τ hτ).2 k (mem_zeroSupport_iff.mpr ?_)
    rwa [mem_posSupport_iff, not_lt] at hk

/-- Support-separation lemma: any simplex vector $t \in T$ that vanishes at some positive
coordinate of every $\tau \in V$ has $\ell_1$-distance at least $\sigma(V)$ from
$\mathrm{conv}\, V$, and hence lies in $\Omega(V)$. -/
theorem mem_omegaSet_of_forall_not_posSupport_subset {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) {t : Fin p → ℝ} (ht : t ∈ simplexSet p)
    (hsep : ∀ τ ∈ V, ∃ k ∈ posSupport τ, t k = 0) : t ∈ omegaSet V := by
  classical
  refine mem_omegaSet_iff.mpr ⟨ht, ?_⟩
  have hconv_ne : (convexHull ℝ (V : Set (Fin p → ℝ))).Nonempty :=
    (Finset.coe_nonempty.mpr hVne).convexHull
  rw [le_l1DistSet_iff hconv_ne]
  intro l hl
  rw [Finset.convexHull_eq] at hl
  rcases hl with ⟨w, hw_nn, hw_sum, hl_eq⟩
  have hl_sum : l = ∑ τ ∈ V, w τ • τ := by
    rw [← hl_eq, Finset.centerMass_eq_of_sum_1 V id hw_sum]
    simp
  let Z : Finset (Fin p) := Finset.univ.filter fun k ↦ t k = 0
  have hl_nn : ∀ k : Fin p, 0 ≤ l k := fun k ↦ by
    rw [hl_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun τ hτ ↦
      mul_nonneg (hw_nn τ hτ) ((mem_simplexSet_iff.mp (hV τ hτ)).1 k)
  have hdist_ge : ∑ k ∈ Z, l k ≤ l1Dist t l := by
    rw [l1Dist_def]
    calc ∑ k ∈ Z, l k
        = ∑ k ∈ Z, |t k - l k| := Finset.sum_congr rfl fun k hk ↦ by
            rw [(Finset.mem_filter.mp hk).2, zero_sub, abs_neg, abs_of_nonneg (hl_nn k)]
      _ ≤ ∑ k : Fin p, |t k - l k| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
              (fun _ _ _ ↦ abs_nonneg _)
  have hZ_sum : ∑ k ∈ Z, l k = ∑ τ ∈ V, w τ * ∑ k ∈ Z, τ k := by
    calc ∑ k ∈ Z, l k
        = ∑ k ∈ Z, ∑ τ ∈ V, w τ * τ k := Finset.sum_congr rfl fun k _ ↦ by
            rw [hl_sum, Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul]
      _ = ∑ τ ∈ V, ∑ k ∈ Z, w τ * τ k := Finset.sum_comm
      _ = ∑ τ ∈ V, w τ * ∑ k ∈ Z, τ k :=
            Finset.sum_congr rfl fun τ _ ↦ (Finset.mul_sum Z (fun k ↦ τ k) (w τ)).symm
  have htau_ge : ∀ τ ∈ V, sigmaVal V ≤ ∑ k ∈ Z, τ k := fun τ hτ ↦ by
    rcases hsep τ hτ with ⟨k₀, hk₀_pos, hk₀_zero⟩
    have hk₀Z : k₀ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_zero⟩
    calc sigmaVal V ≤ τ k₀ := sigmaVal_le_of_pos hτ (mem_posSupport_iff.mp hk₀_pos)
      _ ≤ ∑ k ∈ Z, τ k :=
            Finset.single_le_sum (fun k _ ↦ (mem_simplexSet_iff.mp (hV τ hτ)).1 k) hk₀Z
  calc sigmaVal V
      = (∑ τ ∈ V, w τ) * sigmaVal V := by rw [hw_sum, one_mul]
    _ = ∑ τ ∈ V, w τ * sigmaVal V := Finset.sum_mul V w (sigmaVal V)
    _ ≤ ∑ τ ∈ V, w τ * ∑ k ∈ Z, τ k :=
          Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left (htau_ge τ hτ) (hw_nn τ hτ)
    _ = ∑ k ∈ Z, l k := hZ_sum.symm
    _ ≤ l1Dist t l := hdist_ge

/-- Inclusion $\mathcal{K}_0(V) \subseteq \mathcal{COP}^p$ for every nonempty finite subset
$V \subseteq T$ (`main.tex:478`). -/
theorem coneK0_le_copositiveCone {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) : coneK0 V ≤ copositiveCone (Fin p) := by
  intro D hD
  rw [mem_coneK0_iff] at hD
  rw [mem_copositiveCone_iff_forall_simplexSet]
  have hTne : (simplexSet p).Nonempty := by
    rcases hVne with ⟨τ, hτ⟩
    exact ⟨τ, hV τ hτ⟩
  rcases (isCompact_simplexSet p).exists_isMinOn hTne (continuous_quadForm D).continuousOn with
    ⟨tStar, htStar, hmin⟩
  rcases mem_simplexSet_iff.mp htStar with ⟨htStar_nn, htStar_sum⟩
  intro t ht
  have hle : quadForm D tStar ≤ quadForm D t := hmin ht
  suffices h0 : 0 ≤ quadForm D tStar by linarith
  by_contra hneg
  push Not at hneg
  by_cases hsep : ∀ τ ∈ V, ∃ k ∈ posSupport τ, tStar k = 0
  · linarith [hD.1 tStar (mem_omegaSet_of_forall_not_posSupport_subset hVne hV htStar hsep)]
  · push Not at hsep
    rcases hsep with ⟨τ, hτV, hτ_pos⟩
    have hτT : τ ∈ simplexSet p := hV τ hτV
    rcases mem_simplexSet_iff.mp hτT with ⟨hτ_nn, hτ_sum⟩
    have hS_ne : (posSupport τ).Nonempty := posSupport_nonempty_of_mem_simplexSet hτT
    set μ : ℝ := (posSupport τ).inf' hS_ne (fun k ↦ tStar k / τ k)
    have hμ_pos : 0 < μ := by
      rcases Finset.exists_mem_eq_inf' hS_ne (fun k ↦ tStar k / τ k) with ⟨k₁, hk₁, heq⟩
      have hμ_eq : μ = tStar k₁ / τ k₁ := heq
      rw [hμ_eq]
      exact div_pos (lt_of_le_of_ne (htStar_nn k₁) (Ne.symm (hτ_pos k₁ hk₁)))
        (mem_posSupport_iff.mp hk₁)
    have hμ_le_coord : ∀ k : Fin p, μ * τ k ≤ tStar k := fun k ↦ by
      by_cases hk : k ∈ posSupport τ
      · exact (le_div_iff₀ (mem_posSupport_iff.mp hk)).mp
          (Finset.inf'_le (fun j ↦ tStar j / τ j) hk)
      · have hτk0 : τ k = 0 := by
          rw [mem_posSupport_iff, not_lt] at hk
          exact le_antisymm hk (hτ_nn k)
        rw [hτk0, mul_zero]
        exact htStar_nn k
    have hμ_le_one : μ ≤ 1 := by
      calc μ = μ * ∑ k : Fin p, τ k := by rw [hτ_sum, mul_one]
        _ = ∑ k : Fin p, μ * τ k := Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin p, tStar k := Finset.sum_le_sum fun k _ ↦ hμ_le_coord k
        _ = 1 := htStar_sum
    have hqτ_nn : 0 ≤ quadForm D τ := by
      rw [quadForm_def]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hτ_nn k) (hD.2 τ hτV k)
    have hμ_lt_one : μ < 1 := by
      refine lt_of_le_of_ne hμ_le_one fun hμ1 ↦ ?_
      have hdiff_nn : ∀ j : Fin p, 0 ≤ tStar j - τ j := fun j ↦ by
        have := hμ_le_coord j; rw [hμ1, one_mul] at this; linarith
      have hsum_diff : ∑ j : Fin p, (tStar j - τ j) = 0 := by
        rw [Finset.sum_sub_distrib, htStar_sum, hτ_sum, sub_self]
      have htEq : tStar = τ := funext fun k ↦ by
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hdiff_nn j)).mp
          hsum_diff k (Finset.mem_univ k)
        linarith
      rw [htEq] at hneg
      linarith
    have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt_one
    let s : Fin p → ℝ := (1 - μ)⁻¹ • (tStar - μ • τ)
    have hs_nn : ∀ k : Fin p, 0 ≤ s k := fun k ↦ by
      simp only [s, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr h1m_pos.le) (sub_nonneg.mpr (hμ_le_coord k))
    have hs_mem : s ∈ simplexSet p := by
      refine mem_simplexSet_iff.mpr ⟨hs_nn, ?_⟩
      simp only [s, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, htStar_sum, hτ_sum, mul_one]
      exact inv_mul_cancel₀ h1m_pos.ne'
    have htStar_decomp : tStar = μ • τ + (1 - μ) • s := by
      ext k
      simp only [s, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hne : 1 - μ ≠ 0 := h1m_pos.ne'
      field_simp [hne]; ring
    have hcross_nn : 0 ≤ dotProduct s (D.toMatrix.mulVec τ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hs_nn k) (hD.2 τ hτV k)
    have hexpand : quadForm D tStar =
        μ ^ 2 * quadForm D τ +
        2 * (1 - μ) * μ * dotProduct s (D.toMatrix.mulVec τ) +
        (1 - μ) ^ 2 * quadForm D s := by
      conv_lhs => rw [htStar_decomp]
      rw [quadForm_add_vec, quadForm_smul_vec, quadForm_smul_vec, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hbound : (1 - μ) ^ 2 * quadForm D s ≤ quadForm D tStar := by
      have h1 : 0 ≤ μ ^ 2 * quadForm D τ := mul_nonneg (sq_nonneg μ) hqτ_nn
      have h2 : 0 ≤ 2 * (1 - μ) * μ * dotProduct s (D.toMatrix.mulVec τ) := by positivity
      linarith
    have h1 : (1 - μ) ^ 2 * quadForm D tStar ≤ (1 - μ) ^ 2 * quadForm D s :=
      mul_le_mul_of_nonneg_left (hmin hs_mem) (sq_nonneg (1 - μ))
    have hsq_lt : (1 - μ) ^ 2 < 1 := by nlinarith
    nlinarith

/-- Inclusion $\overline{\mathcal{K}}_0(V) \subseteq \mathcal{COP}^p$ for every nonempty finite
subset $V \subseteq T$ (`main.tex:535`). -/
theorem coneK0Bar_le_copositiveCone {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) : coneK0Bar V ≤ copositiveCone (Fin p) :=
  le_trans (coneK0Bar_le_coneK0 V) (coneK0_le_copositiveCone hVne hV)

/-- Feasibility equivalence with the cone $\overline{\mathcal{K}}_0(V)$ for any nonempty finite
subset $V \subseteq T_{im}$. -/
theorem LinearCoP.mem_feasibleSet_iff_mem_coneK0Bar (P : LinearCoP n p) {V : Finset (Fin p → ℝ)}
    (hVne : V.Nonempty) (hV : ∀ τ ∈ V, τ ∈ P.immobileIndices) {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ P.eval x ∈ coneK0Bar V := by
  constructor
  · intro hx
    refine mem_coneK0Bar_iff.mpr ⟨fun t ht ↦
      (P.mem_feasibleSet_iff_forall_simplexSet.mp hx) t (mem_omegaSet_iff.mp ht).1,
      fun τ hτ ↦ ?_⟩
    rcases P.mem_immobileIndices_iff.mp (hV τ hτ) with ⟨hτT, hτZero⟩
    have hfirst := mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
      (mem_simplexSet_iff.mp hτT).1 (hτZero x hx)
    exact ⟨hfirst.2, fun k _ ↦ hfirst.1 k⟩
  · intro hx
    have hVT : ∀ τ ∈ V, τ ∈ simplexSet p := fun τ hτ ↦ (P.mem_immobileIndices_iff.mp (hV τ hτ)).1
    exact P.mem_feasibleSet_iff.mpr (coneK0Bar_le_copositiveCone hVne hVT hx)

/-- Feasibility equivalence with the cone $\mathcal{K}_0(V)$ for any nonempty finite subset
$V \subseteq T_{im}$. -/
theorem LinearCoP.mem_feasibleSet_iff_mem_coneK0 (P : LinearCoP n p) {V : Finset (Fin p → ℝ)}
    (hVne : V.Nonempty) (hV : ∀ τ ∈ V, τ ∈ P.immobileIndices) {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ P.eval x ∈ coneK0 V :=
  ⟨fun hx ↦ coneK0Bar_le_coneK0 V ((P.mem_feasibleSet_iff_mem_coneK0Bar hVne hV).mp hx),
   fun hx ↦ P.mem_feasibleSet_iff.mpr
     (coneK0_le_copositiveCone hVne (fun τ hτ ↦ (P.mem_immobileIndices_iff.mp (hV τ hτ)).1) hx)⟩

/-- Theorem 1 (`L25-02-1`, `main.tex:333-336`): for any nonempty finite $V \subseteq T_{im}$,
the reformulated feasible set $\mathcal{X}(V)$ coincides with the original feasible set $X$. -/
theorem LinearCoP.theorem1_calX_eq_feasibleSet (P : LinearCoP n p) {V : Finset (Fin p → ℝ)}
    (hVne : V.Nonempty) (hV : ∀ τ ∈ V, τ ∈ P.immobileIndices) :
    P.calX V = P.feasibleSet := by
  ext x
  rw [P.mem_calX_iff, P.mem_feasibleSet_iff_mem_coneK0 hVne hV, mem_coneK0_iff, and_comm]

/-! ### Slater-Type Condition (Eq. (13)) on $\Omega(W)$ -/

/-- Strengthened Slater-type condition: when $X \neq \emptyset$ and $T_{im} \neq \emptyset$, there
exists $\bar{x} \in X$ such that $t^\top \mathcal{A}(\bar{x}) t > 0$ for all $t \in \Omega(W)$ and
$(\mathcal{A}(\bar{x})\tau)_k > 0$ for every $\tau \in W$ and every coordinate $k$ for which some
feasible point achieves $(\mathcal{A}(x)\tau)_k > 0$. -/
theorem LinearCoP.exists_slater_type_and_mulVec_pos (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) (hTim : P.immobileIndices.Nonempty) :
    ∃ xBar ∈ P.feasibleSet,
      (∀ t ∈ omegaSet P.immobileVertices, 0 < quadForm (P.eval xBar) t) ∧
      (∀ τ ∈ P.immobileVertices, ∀ k : Fin p,
        (∃ x ∈ P.feasibleSet, 0 < ((P.eval x).toMatrix.mulVec τ) k) →
          0 < ((P.eval xBar).toMatrix.mulVec τ) k) := by
  rcases (intrinsicInterior_nonempty P.convex_feasibleSet).mpr hX with ⟨xBar, hxBar⟩
  rcases P.mem_intrinsicInterior_properties hxBar with ⟨hxBar_mem, hiff, hmul⟩
  have hWne : P.immobileVertices.Nonempty := P.immobileVertices_nonempty hX hTim
  have hWT : ∀ τ ∈ P.immobileVertices, τ ∈ simplexSet p := fun τ hτ ↦
    (P.mem_immobileIndices_iff.mp (P.immobileVertices_subset_immobileIndices hX τ hτ)).1
  have hdisj : Disjoint (omegaSet P.immobileVertices) (convexHull ℝ P.immobileIndices) := by
    rw [← P.convexHull_immobileVertices_eq hX]
    exact omegaSet_disjoint_convexHull hWne hWT
  refine ⟨xBar, hxBar_mem, fun t ht ↦ ?_, fun τ hτ k hex ↦ ?_⟩
  · have htT : t ∈ simplexSet p := (mem_omegaSet_iff.mp ht).1
    have ht_not_tim : t ∉ P.immobileIndices := fun htim ↦
      Set.disjoint_left.mp hdisj ht (subset_convexHull ℝ P.immobileIndices htim)
    have hne : quadForm (P.eval xBar) t ≠ 0 := mt (hiff t htT).mpr ht_not_tim
    have hge : 0 ≤ quadForm (P.eval xBar) t :=
      (P.mem_feasibleSet_iff_forall_simplexSet.mp hxBar_mem) t htT
    exact lt_of_le_of_ne hge (Ne.symm hne)
  · exact hmul τ (P.immobileVertices_subset_immobileIndices hX τ hτ) k hex

/-- Slater-type condition (Eq. (13), `S-type`, `main.tex:420`): when $X \neq \emptyset$ and
$T_{im} \neq \emptyset$, there exists $\bar{x} \in X$ such that
$t^\top \mathcal{A}(\bar{x}) t > 0$ for all $t \in \Omega(W)$. -/
theorem LinearCoP.exists_slater_type_on_omegaSet (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) (hTim : P.immobileIndices.Nonempty) :
    ∃ xBar ∈ P.feasibleSet, ∀ t ∈ omegaSet P.immobileVertices, 0 < quadForm (P.eval xBar) t := by
  rcases P.exists_slater_type_and_mulVec_pos hX hTim with ⟨xBar, hxBar, hpos, _⟩
  exact ⟨xBar, hxBar, hpos⟩

end Papers.arxiv_2109_00080
