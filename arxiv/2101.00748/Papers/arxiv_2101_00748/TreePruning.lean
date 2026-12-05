module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2101_00748.Defs

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2101_00748.DotProductPaths
import Papers.arxiv_2101_00748.SphereFourier

/-!
# Degree Pruning, Tree Map Enumerators, and Cayley Counts over $F^d$

Degree-pruned vertex subsets $E^*$, Chebyshev first- and second-moment pruning bounds, tree map
and embedding enumerators, spanning-supergraph counts (`2 ^ (choose (r + 1) 2 - r)`), Cayley's
formula (`(r + 1) ^ (r - 1)`), and leaf existence for finite trees (`arXiv:2101.00748v1`). All
public declarations live in `namespace Papers.arxiv_2101_00748` without `[DecidableEq F]` or
`[DecidableEq V]` binders.

## Main declarations

- **Degree-pruned subsets & pruning bounds**: `prunedDistSet`, `prunedProdSet`,
  `prunedDistSet_subset`, `prunedProdSet_subset`, `mem_prunedDistSet_iff`,
  `mem_prunedProdSet_iff`, `distEdgeOp_le_of_mem_prunedDistSet`,
  `prodEdgeOp_le_of_mem_prunedProdSet`, `ncard_prunedDistSet_neighbor_le`,
  `ncard_prunedProdSet_neighbor_le`, `card_sdiff_prunedDistSet_le`,
  `card_sub_prunedDistSet_le`, `card_sdiff_prunedProdSet_le`, `card_sub_prunedProdSet_le`,
  `card_sdiff_prunedDistSet_le_sq`, `card_sub_prunedDistSet_le_sq`,
  `card_sdiff_prunedProdSet_le_sq`, `card_sub_prunedProdSet_le_sq`,
  `card_sub_prunedDistSet3_le`, `card_sub_prunedProdSet3_le`.
- **Tree maps, embeddings, supergraphs & Cayley**: `distTreeMapCount`, `prodTreeMapCount`,
  `distTreeEmbeddingCount`, `prodTreeEmbeddingCount`, `distTreeMapCount_mono`,
  `prodTreeMapCount_mono`, `distTreeEmbeddingCount_mono`, `prodTreeEmbeddingCount_mono`,
  `distTreeEmbeddingCount_le_distTreeMapCount`, `prodTreeEmbeddingCount_le_prodTreeMapCount`,
  `distTreeMapCount_eq_natCard_hom`, `distTreeEmbeddingCount_eq_natCard_injHom`,
  `prodTreeEmbeddingCount_eq_natCard_injHom`, `spanningSupergraphCount`,
  `spanningSupergraphCount_eq`, `ncard_labeledTree_eq`, `exists_leaf_ne_of_isTree`,
  `exists_leaf_of_isTree`.

## Source correspondence (`main.tex`, `arXiv:2101.00748v1`)

- Section 4 (`main.tex:818-835, 910-914`): `prunedDistSet`, `prunedProdSet`,
  `card_sdiff_prunedDistSet_le`, `card_sdiff_prunedProdSet_le`, `distTreeMapCount`,
  `prodTreeMapCount`, `distTreeEmbeddingCount`, `prodTreeEmbeddingCount`,
  `spanningSupergraphCount`, `spanningSupergraphCount_eq`, `ncard_labeledTree_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Degree-pruned vertex sets and pruning bounds -/

section DegreePruning

/-- Degree-pruned subset
$E^{\mathrm{dist}} = \{x \in E : A_t(1_E)(x) \le \lambda |E| / |F|\}$ for the distance
graph. -/
noncomputable def prunedDistSet {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) : Finset (Fin d → F) := by
  classical
  exact E.filter fun x ↦
    distEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ))

theorem prunedDistSet_def {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) :
    prunedDistSet E t lam =
      let _ := Classical.decPred fun x : Fin d → F ↦
        distEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ))
      E.filter fun x ↦
        distEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) := by
  rw [prunedDistSet]

/-- Degree-pruned subset
$E^{\mathrm{prod}} = \{x \in E : R_t(1_E)(x) \le \lambda |E| / |F|\}$ for the dot-product
graph. -/
noncomputable def prunedProdSet {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) : Finset (Fin d → F) := by
  classical
  exact E.filter fun x ↦
    prodEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ))

theorem prunedProdSet_def {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) :
    prunedProdSet E t lam =
      let _ := Classical.decPred fun x : Fin d → F ↦
        prodEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ))
      E.filter fun x ↦
        prodEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) := by
  rw [prunedProdSet]

/-- Every element of `prunedDistSet E t lam` lies in `E`. -/
theorem prunedDistSet_subset {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) : prunedDistSet E t lam ⊆ E := by
  classical
  rw [prunedDistSet_def]; exact Finset.filter_subset _ E

/-- Every element of `prunedProdSet E t lam` lies in `E`. -/
theorem prunedProdSet_subset {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) : prunedProdSet E t lam ⊆ E := by
  classical
  rw [prunedProdSet_def]; exact Finset.filter_subset _ E

@[simp, grind =] theorem mem_prunedDistSet_iff {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {lam : ℝ} {x : Fin d → F} :
    x ∈ prunedDistSet E t lam ↔
      x ∈ E ∧ distEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  rw [prunedDistSet_def, Finset.mem_filter]

@[simp, grind =] theorem mem_prunedProdSet_iff {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {lam : ℝ} {x : Fin d → F} :
    x ∈ prunedProdSet E t lam ↔
      x ∈ E ∧ prodEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  rw [prunedProdSet_def, Finset.mem_filter]

/-- Every vertex in `prunedDistSet E t lam` has degree at most `lam * (|E| / |F|)` in `E`. -/
theorem distEdgeOp_le_of_mem_prunedDistSet {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {lam : ℝ} {x : Fin d → F}
    (hx : x ∈ prunedDistSet E t lam) :
    distEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) :=
  (mem_prunedDistSet_iff.mp hx).2

/-- Every vertex in `prunedProdSet E t lam` has degree at most `lam * (|E| / |F|)` in `E`. -/
theorem prodEdgeOp_le_of_mem_prunedProdSet {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {lam : ℝ} {x : Fin d → F}
    (hx : x ∈ prunedProdSet E t lam) :
    prodEdgeOp t (setIndicator E) x ≤ lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) :=
  (mem_prunedProdSet_iff.mp hx).2

private lemma setIndicator_le_of_subset {α : Type*} {S E : Finset α} (hSE : S ⊆ E) (y : α) :
    setIndicator S y ≤ setIndicator E y := by
  by_cases hy : y ∈ S
  · rw [setIndicator_of_mem hy, setIndicator_of_mem (hSE hy)]
  · rw [setIndicator_of_notMem hy]; exact setIndicator_nonneg E y

/-- Induced-degree bound for `prunedDistSet`. -/
theorem sum_distKernel_prunedDistSet_le {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {lam : ℝ} {x : Fin d → F}
    (hx : x ∈ prunedDistSet E t lam) :
    (∑ y : Fin d → F, distKernel t x y * setIndicator (prunedDistSet E t lam) y) ≤
      lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) :=
  (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
    (setIndicator_le_of_subset (prunedDistSet_subset E t lam) y) (distKernel_nonneg t x y)).trans <|
    (distEdgeOp_eq_sum_distKernel t (setIndicator E) x).symm.trans_le
      (distEdgeOp_le_of_mem_prunedDistSet hx)

/-- Induced-degree bound for `prunedProdSet`. -/
theorem sum_prodKernel_prunedProdSet_le {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {lam : ℝ} {x : Fin d → F}
    (hx : x ∈ prunedProdSet E t lam) :
    (∑ y : Fin d → F, prodKernel t x y * setIndicator (prunedProdSet E t lam) y) ≤
      lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) :=
  (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
    (setIndicator_le_of_subset (prunedProdSet_subset E t lam) y) (prodKernel_nonneg t x y)).trans <|
    (prodEdgeOp_eq_sum_prodKernel t (setIndicator E) x).symm.trans_le
      (prodEdgeOp_le_of_mem_prunedProdSet hx)

private lemma ncard_filter_eq_sum_kernel_mul_setIndicator {α : Type*} [Fintype α] (S : Finset α)
    (R : α → Prop) (K : α → ℝ) (h1 : ∀ y, R y → K y = 1) (h0 : ∀ y, ¬R y → K y = 0) :
    ({y : α | y ∈ S ∧ R y}.ncard : ℝ) = ∑ y : α, K y * setIndicator S y := by
  classical
  rw [← show ((S.filter R : Finset α) : Set α) = {y : α | y ∈ S ∧ R y} by ext y; simp,
    Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ y : α, K y * setIndicator S y =
      if y ∈ S then (if R y then (1 : ℝ) else 0) else 0 := fun y ↦ by
    by_cases hy : y ∈ S <;> by_cases hR : R y <;>
      simp [hy, hR, setIndicator_of_mem, setIndicator_of_notMem, h1, h0]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp

/-- Induced neighbor cardinality bound in `prunedDistSet E t lam`. -/
theorem ncard_prunedDistSet_neighbor_le {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) :
    ∀ x ∈ prunedDistSet E t lam,
      ({y : Fin d → F | y ∈ prunedDistSet E t lam ∧ sqDist x y = t}.ncard : ℝ) ≤
        lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) := fun x hx ↦ by
  rw [ncard_filter_eq_sum_kernel_mul_setIndicator (prunedDistSet E t lam)
    (fun y ↦ sqDist x y = t) (distKernel t x) (fun _ h ↦ distKernel_of_eq h)
    (fun _ h ↦ distKernel_of_ne h)]
  exact sum_distKernel_prunedDistSet_le hx

/-- Induced neighbor cardinality bound in `prunedProdSet E t lam`. -/
theorem ncard_prunedProdSet_neighbor_le {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (lam : ℝ) :
    ∀ x ∈ prunedProdSet E t lam,
      ({y : Fin d → F | y ∈ prunedProdSet E t lam ∧ x ⬝ᵥ y = t}.ncard : ℝ) ≤
        lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) := fun x hx ↦ by
  rw [ncard_filter_eq_sum_kernel_mul_setIndicator (prunedProdSet E t lam)
    (fun y ↦ x ⬝ᵥ y = t) (prodKernel t x) (fun _ h ↦ prodKernel_of_eq h)
    (fun _ h ↦ prodKernel_of_ne h)]
  exact sum_prodKernel_prunedProdSet_le hx

private lemma sum_setIndicator_mul_edgeOp_eq {α : Type*} [Fintype α] (B E : Finset α)
    (K : α → α → ℝ) :
    (∑ x ∈ B, ∑ y : α, K x y * setIndicator E y) =
      ∑ x : α, ∑ y : α, setIndicator B x * setIndicator E y * K x y := by
  classical
  have hterm : ∀ x : α, (∑ y : α, setIndicator B x * setIndicator E y * K x y) =
      if x ∈ B then ∑ y : α, K x y * setIndicator E y else 0 := fun x ↦ by
    by_cases hx : x ∈ B
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [setIndicator_of_mem hx, one_mul, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [setIndicator_of_notMem hx, zero_mul, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma rpow_add_one_div_two_eq_mul {q : ℝ} (hq : 0 < q) (d : ℕ) :
    q ^ (((d : ℝ) + 1) / 2) = q ^ (((d : ℝ) - 1) / 2) * q := by
  rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add hq, Real.rpow_one]

private lemma sq_rpow_add_one_div_two {q : ℝ} (hq : 0 ≤ q) (d : ℕ) :
    (q ^ (((d : ℝ) + 1) / 2)) ^ 2 = q ^ (d + 1) := by
  rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq,
    show (((d : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private lemma prodPathCount_one_eq_sum_kernel {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) :
    (prodPathCount E t 1 : ℝ) =
      ∑ x : Fin d → F, ∑ y : Fin d → F, setIndicator E x * setIndicator E y * prodKernel t x y := by
  rw [prodPathCount_eq_sum_prodKernel]
  let e := Fin.consEquiv (fun _ : Fin 2 ↦ Fin d → F)
  let e1 : (Fin d → F) ≃ (Fin 1 → Fin d → F) :=
    ⟨fun y _ ↦ y, fun z ↦ z 0, fun _ ↦ rfl, fun z ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦
    (e1.sum_comp _).symm.trans (Finset.sum_congr rfl fun y _ ↦ by simp [e, e1])

private lemma ncard_sdiff_coe_eq_sub {α : Type*} {S E : Finset α} (hSE : S ⊆ E) :
    (((E : Set α) \ (S : Set α)).ncard : ℝ) = (E.card : ℝ) - (S.card : ℝ) := by
  classical
  rw [← Finset.coe_sdiff, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hSE,
    Nat.cast_sub (Finset.card_le_card hSE)]

private lemma card_sdiff_pruned_of_path {F : Type*} [Fintype F] [Nonempty F] {d : ℕ} {c lam : ℝ}
    (hlam : 0 < lam) {E S : Finset (Fin d → F)} (K : (Fin d → F) → (Fin d → F) → ℝ)
    (hK_nonneg : ∀ x y, 0 ≤ K x y)
    (hbad : ∀ x ∈ E, x ∉ S →
      lam * ((E.card : ℝ) / (Fintype.card F : ℝ)) < ∑ y : Fin d → F, K x y * setIndicator E y)
    (hE : c * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    (hE_pos : 0 < (E.card : ℝ))
    (hP : (∑ x : Fin d → F, ∑ y : Fin d → F, setIndicator E x * setIndicator E y * K x y) -
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ≤
      c * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ)) :
    (((E : Set (Fin d → F)) \ (S : Set (Fin d → F))).ncard : ℝ) ≤ 2 * (E.card : ℝ) / lam := by
  classical
  rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
  set q : ℝ := (Fintype.card F : ℝ); have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_rem : c * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) ≤ (E.card : ℝ) ^ 2 / q := by
    have hdiv : c * q ^ (((d : ℝ) - 1) / 2) ≤ (E.card : ℝ) / q := by
      rwa [le_div_iff₀ hq, mul_assoc, ← rpow_add_one_div_two_eq_mul hq d]
    exact (mul_le_mul_of_nonneg_right hdiv hE_pos.le).trans_eq (by ring)
  have hB_sum : lam * ((E.card : ℝ) / q) * ((E \ S).card : ℝ) ≤ 2 * (E.card : ℝ) ^ 2 / q := calc
    lam * ((E.card : ℝ) / q) * ((E \ S).card : ℝ)
        = ∑ _x ∈ E \ S, lam * ((E.card : ℝ) / q) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ E \ S, ∑ y : Fin d → F, K x y * setIndicator E y :=
        Finset.sum_le_sum fun x hx ↦
          (hbad x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2).le
    _ ≤ ∑ x : Fin d → F, ∑ y : Fin d → F, setIndicator E x * setIndicator E y * K x y := by
        rw [← sum_setIndicator_mul_edgeOp_eq E E K]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hK_nonneg _ y) (setIndicator_nonneg E y)
    _ ≤ (E.card : ℝ) ^ 2 / q + c * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) :=
        sub_le_iff_le_add'.mp hP
    _ ≤ 2 * (E.card : ℝ) ^ 2 / q := (add_le_add le_rfl hq_rem).trans_eq (by ring)
  rw [le_div_iff₀ hlam]
  have hcast : ((E \ S).card : ℝ) * lam * ((E.card : ℝ) / q) ≤
      2 * (E.card : ℝ) * ((E.card : ℝ) / q) :=
    ((by ring : _ = lam * ((E.card : ℝ) / q) * ((E \ S).card : ℝ)).le.trans
      (hB_sum.trans_eq (by ring)))
  exact le_of_mul_le_mul_right hcast (div_pos hE_pos hq)

/-- Chebyshev first-moment pruning bound for `prunedDistSet` (`main.tex:828`). -/
theorem card_sdiff_prunedDistSet_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) (E : Finset (Fin d → F))
    {lam : ℝ} (hlam : 0 < lam)
    (hE : 2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (((E : Set (Fin d → F)) \ (prunedDistSet E t lam : Set (Fin d → F))).ncard : ℝ) ≤
      2 * (E.card : ℝ) / lam := by
  have hP := (abs_le.mp (abs_distPathCount_one_sub_le hchar hd ht E)).2
  rw [distPathCount_one_eq_sum_distKernel, ← div_eq_mul_inv] at hP
  refine card_sdiff_pruned_of_path (c := 2) hlam (distKernel t) (distKernel_nonneg t)
    (fun x hx hnot ↦ ?_) hE (lt_of_lt_of_le (by positivity) hE) hP
  rw [← distEdgeOp_eq_sum_distKernel]
  exact lt_of_not_ge fun hle ↦ hnot (mem_prunedDistSet_iff.mpr ⟨hx, hle⟩)

/-- Difference-form Chebyshev pruning bound `|E| - |E^{dist}| ≤ 2 * |E| / lam`. -/
theorem card_sub_prunedDistSet_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) (E : Finset (Fin d → F))
    {lam : ℝ} (hlam : 0 < lam)
    (hE : 2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (E.card : ℝ) - ((prunedDistSet E t lam).card : ℝ) ≤ 2 * (E.card : ℝ) / lam :=
  (ncard_sdiff_coe_eq_sub (prunedDistSet_subset E t lam)).symm.trans_le
    (card_sdiff_prunedDistSet_le hchar hd ht E hlam hE)

/-- Chebyshev first-moment pruning bound for `prunedProdSet` (`main.tex:829`). -/
theorem card_sdiff_prunedProdSet_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) {lam : ℝ} (hlam : 0 < lam)
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (((E : Set (Fin d → F)) \ (prunedProdSet E t lam : Set (Fin d → F))).ncard : ℝ) ≤
      2 * (E.card : ℝ) / lam := by
  have hP := (abs_le.mp (abs_prodPathCount_one_sub_le ht E)).2
  rw [prodPathCount_one_eq_sum_kernel, ← div_eq_mul_inv] at hP
  refine card_sdiff_pruned_of_path (c := 1) hlam (prodKernel t) (prodKernel_nonneg t)
    (fun x hx hnot ↦ ?_) (by simpa only [one_mul] using hE) (lt_of_lt_of_le (by positivity) hE)
    (by simpa only [one_mul] using hP)
  rw [← prodEdgeOp_eq_sum_prodKernel]
  exact lt_of_not_ge fun hle ↦ hnot (mem_prunedProdSet_iff.mpr ⟨hx, hle⟩)

/-- Difference-form Chebyshev pruning bound `|E| - |E^{prod}| ≤ 2 * |E| / lam`. -/
theorem card_sub_prunedProdSet_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) {lam : ℝ} (hlam : 0 < lam)
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (E.card : ℝ) - ((prunedProdSet E t lam).card : ℝ) ≤ 2 * (E.card : ℝ) / lam :=
  (ncard_sdiff_coe_eq_sub (prunedProdSet_subset E t lam)).symm.trans_le
    (card_sdiff_prunedProdSet_le ht E hlam hE)

private lemma card_sdiff_pruned_second_moment {α : Type*} [Fintype α]
    {d : ℕ} {q lam c : ℝ} (hq : 0 < q) (hlam : 1 < lam) (_hc : 0 ≤ c) {E S : Finset α}
    (hE_pos : 0 < (E.card : ℝ)) (K : α → α → ℝ)
    (hbad : ∀ x ∈ E, x ∉ S → lam * ((E.card : ℝ) / q) < ∑ y : α, K x y * setIndicator E y)
    (hbilin : ∀ B : Finset α,
      |(∑ x : α, ∑ y : α, setIndicator B x * setIndicator E y * K x y) -
          q⁻¹ * l1Norm (setIndicator B) * l1Norm (setIndicator E)| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm (setIndicator B) * l2Norm (setIndicator E)) :
    (((E : Set α) \ (S : Set α)).ncard : ℝ) ≤
      (c ^ 2 / (lam - 1) ^ 2) * (q ^ (d + 1) / (E.card : ℝ) ^ 2) * (E.card : ℝ) := by
  classical
  rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
  let B : Finset α := E \ S
  rcases B.eq_empty_or_nonempty with hB_empty | hB_ne
  · change (B.card : ℝ) ≤ _; rw [hB_empty, Finset.card_empty, Nat.cast_zero]; positivity
  have hB_pos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hB_sum : lam * ((E.card : ℝ) / q) * (B.card : ℝ) ≤
      ∑ x : α, ∑ y : α, setIndicator B x * setIndicator E y * K x y := by
    rw [← sum_setIndicator_mul_edgeOp_eq]
    exact (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] :
      lam * ((E.card : ℝ) / q) * (B.card : ℝ) = ∑ _x ∈ B, _).trans_le
      (Finset.sum_le_sum fun x hx ↦
        (hbad x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2).le)
  have hbi := (abs_le.mp (hbilin B)).2; simp_rw [l1Norm_setIndicator, l2Norm_setIndicator] at hbi
  have hstep1 : (lam - 1) * ((E.card : ℝ) * (B.card : ℝ) / q) ≤
      c * q ^ (((d : ℝ) - 1) / 2) * (Real.sqrt (B.card : ℝ) * Real.sqrt (E.card : ℝ)) := by
    linarith [show q⁻¹ * (B.card : ℝ) * (E.card : ℝ) = (E.card : ℝ) * (B.card : ℝ) / q by ring,
      show lam * ((E.card : ℝ) / q) * (B.card : ℝ) - (E.card : ℝ) * (B.card : ℝ) / q =
        (lam - 1) * ((E.card : ℝ) * (B.card : ℝ) / q) by ring]
  have hstep3 : (lam - 1) * Real.sqrt (B.card : ℝ) * Real.sqrt (E.card : ℝ) ≤
      c * q ^ (((d : ℝ) + 1) / 2) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hE_pos))
    calc (lam - 1) * Real.sqrt (B.card : ℝ) * Real.sqrt (E.card : ℝ) *
            (Real.sqrt (B.card : ℝ) * Real.sqrt (E.card : ℝ))
        = (lam - 1) * ((Real.sqrt (E.card : ℝ) * Real.sqrt (E.card : ℝ)) *
            (Real.sqrt (B.card : ℝ) * Real.sqrt (B.card : ℝ))) := by ring
      _ = (lam - 1) * ((E.card : ℝ) * (B.card : ℝ) / q) * q := by
          rw [Real.mul_self_sqrt hE_pos.le, Real.mul_self_sqrt hB_pos.le]; field_simp [hq.ne']
      _ ≤ c * q ^ (((d : ℝ) + 1) / 2) * (Real.sqrt (B.card : ℝ) * Real.sqrt (E.card : ℝ)) :=
          (mul_le_mul_of_nonneg_right hstep1 hq.le).trans_eq
            (by rw [rpow_add_one_div_two_eq_mul hq d]; ring)
  have hsq : (lam - 1) ^ 2 * (B.card : ℝ) * (E.card : ℝ) ≤ c ^ 2 * q ^ (d + 1) := by
    have h := pow_le_pow_left₀ (by positivity) hstep3 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt hE_pos.le,
      mul_pow, sq_rpow_add_one_div_two hq.le d] at h
  rw [show (c ^ 2 / (lam - 1) ^ 2) * (q ^ (d + 1) / (E.card : ℝ) ^ 2) * (E.card : ℝ) =
      (c ^ 2 * q ^ (d + 1)) / ((lam - 1) ^ 2 * (E.card : ℝ)) by
    field_simp [hE_pos.ne', (sub_pos.mpr hlam).ne'],
    le_div_iff₀ (mul_pos (sq_pos_of_pos (sub_pos.mpr hlam)) hE_pos)]
  linarith

/-- Second-moment (`[IR07]`) pruning bound for `prunedDistSet`. -/
theorem card_sdiff_prunedDistSet_le_sq {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) (E : Finset (Fin d → F))
    {lam : ℝ} (hlam : 1 < lam) (hM : 0 < (E.card : ℝ)) :
    (((E : Set (Fin d → F)) \ (prunedDistSet E t lam : Set (Fin d → F))).ncard : ℝ) ≤
      (4 / (lam - 1) ^ 2) * ((Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2) *
        (E.card : ℝ) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact card_sdiff_pruned_second_moment (d := d) (q := (Fintype.card F : ℝ)) (c := 2)
    (Nat.cast_pos.mpr Fintype.card_pos) hlam (by norm_num) hM (distKernel t)
    (fun x hx hnot ↦ by
      rw [← distEdgeOp_eq_sum_distKernel]
      exact lt_of_not_ge fun hle ↦ hnot (mem_prunedDistSet_iff.mpr ⟨hx, hle⟩))
    (fun B ↦ abs_sum_distKernel_sub_le hchar hd ht (setIndicator_nonneg B) (setIndicator_nonneg E))

/-- Difference-form second-moment pruning bound for `prunedDistSet`. -/
theorem card_sub_prunedDistSet_le_sq {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) (E : Finset (Fin d → F))
    {lam : ℝ} (hlam : 1 < lam) (hM : 0 < (E.card : ℝ)) :
    (E.card : ℝ) - ((prunedDistSet E t lam).card : ℝ) ≤
      (4 / (lam - 1) ^ 2) * ((Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2) *
        (E.card : ℝ) :=
  (ncard_sdiff_coe_eq_sub (prunedDistSet_subset E t lam)).symm.trans_le
    (card_sdiff_prunedDistSet_le_sq hchar hd ht E hlam hM)

/-- Second-moment (`[HI08]`) pruning bound for `prunedProdSet`. -/
theorem card_sdiff_prunedProdSet_le_sq {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) {lam : ℝ} (hlam : 1 < lam)
    (hM : 0 < (E.card : ℝ)) :
    (((E : Set (Fin d → F)) \ (prunedProdSet E t lam : Set (Fin d → F))).ncard : ℝ) ≤
      (1 / (lam - 1) ^ 2) * ((Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2) *
        (E.card : ℝ) := by
  simpa only [one_pow] using card_sdiff_pruned_second_moment (d := d) (q := (Fintype.card F : ℝ))
    (c := 1) (E := E) (S := prunedProdSet E t lam) (Nat.cast_pos.mpr Fintype.card_pos) hlam
    zero_le_one hM (prodKernel t)
    (fun x hx hnot ↦ by
      rw [← prodEdgeOp_eq_sum_prodKernel]
      exact lt_of_not_ge fun hle ↦ hnot (mem_prunedProdSet_iff.mpr ⟨hx, hle⟩))
    (fun B ↦
      (abs_sum_prodKernel_sub_le ht (setIndicator_nonneg B) (setIndicator_nonneg E)).trans_eq
        (by ring))

/-- Difference-form second-moment pruning bound for `prunedProdSet`. -/
theorem card_sub_prunedProdSet_le_sq {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) {lam : ℝ} (hlam : 1 < lam)
    (hM : 0 < (E.card : ℝ)) :
    (E.card : ℝ) - ((prunedProdSet E t lam).card : ℝ) ≤
      (1 / (lam - 1) ^ 2) * ((Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2) *
        (E.card : ℝ) :=
  (ncard_sdiff_coe_eq_sub (prunedProdSet_subset E t lam)).symm.trans_le
    (card_sdiff_prunedProdSet_le_sq ht E hlam hM)

/-- Difference-form second-moment pruning bound at `lam = 3` for `prunedDistSet`. -/
theorem card_sub_prunedDistSet3_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0) (E : Finset (Fin d → F))
    (hM : 0 < (E.card : ℝ)) :
    (E.card : ℝ) - ((prunedDistSet E t 3).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) :=
  (card_sub_prunedDistSet_le_sq hchar hd ht E (by norm_num) hM).trans_eq
    (by field_simp [hM.ne']; norm_num)

/-- Difference-form second-moment pruning bound at `lam = 3` for `prunedProdSet`. -/
theorem card_sub_prunedProdSet3_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) (hM : 0 < (E.card : ℝ)) :
    (E.card : ℝ) - ((prunedProdSet E t 3).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) :=
  (card_sub_prunedProdSet_le_sq ht E (by norm_num) hM).trans <| by
    rw [show (1 / (3 - 1 : ℝ) ^ 2) * ((Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2) *
        (E.card : ℝ) = (1 / 4 : ℝ) * ((Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ)) by
      field_simp [hM.ne']; norm_num]
    nlinarith [show (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) by positivity]

end DegreePruning

/-! ### 2. Tree homomorphisms, embeddings, spanning supergraphs, and Cayley count -/

section TreeCountsAndCayley

/-- Finiteness of the set of functions `V → α` taking values in a finite set `E`. -/
theorem finite_fun_mem_finset {V α : Type*} [Finite V] (E : Finset α) :
    {σ : V → α | ∀ v, σ v ∈ E}.Finite :=
  (Set.finite_range fun (u : V → ↥E) v ↦ (u v).1).subset fun σ hσ ↦ ⟨fun v ↦ ⟨σ v, hσ v⟩, rfl⟩

/-- Number of edge-preserving maps $\sigma : V \to E$ from `T` into the distance graph. -/
noncomputable def distTreeMapCount {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) : ℕ :=
  {σ : V → Fin d → F | (∀ v, σ v ∈ E) ∧ ∀ u v, T.Adj u v → sqDist (σ u) (σ v) = t}.ncard

theorem distTreeMapCount_def {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    distTreeMapCount T E t =
      {σ : V → Fin d → F | (∀ v, σ v ∈ E) ∧ ∀ u v, T.Adj u v → sqDist (σ u) (σ v) = t}.ncard :=
  by rw [distTreeMapCount]

/-- Number of edge-preserving maps $\sigma : V \to E$ from `T` into the dot-product graph. -/
noncomputable def prodTreeMapCount {V : Type*} {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) : ℕ :=
  {σ : V → Fin d → F | (∀ v, σ v ∈ E) ∧ ∀ u v, T.Adj u v → σ u ⬝ᵥ σ v = t}.ncard

theorem prodTreeMapCount_def {V : Type*} {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    prodTreeMapCount T E t =
      {σ : V → Fin d → F | (∀ v, σ v ∈ E) ∧ ∀ u v, T.Adj u v → σ u ⬝ᵥ σ v = t}.ncard := by
  rw [prodTreeMapCount]

/-- Number $n_T$ of injective edge-preserving maps of `T` into the distance graph. -/
noncomputable def distTreeEmbeddingCount {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) : ℕ :=
  {σ : V → Fin d → F |
    (∀ v, σ v ∈ E) ∧ (∀ u v, T.Adj u v → sqDist (σ u) (σ v) = t) ∧ Function.Injective σ}.ncard

theorem distTreeEmbeddingCount_def {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    distTreeEmbeddingCount T E t =
      {σ : V → Fin d → F |
        (∀ v, σ v ∈ E) ∧
          (∀ u v, T.Adj u v → sqDist (σ u) (σ v) = t) ∧ Function.Injective σ}.ncard := by
  rw [distTreeEmbeddingCount]

/-- Number $n_T$ of injective edge-preserving maps of `T` into the dot-product graph. -/
noncomputable def prodTreeEmbeddingCount {V : Type*} {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) : ℕ :=
  {σ : V → Fin d → F |
    (∀ v, σ v ∈ E) ∧ (∀ u v, T.Adj u v → σ u ⬝ᵥ σ v = t) ∧ Function.Injective σ}.ncard

theorem prodTreeEmbeddingCount_def {V : Type*} {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    prodTreeEmbeddingCount T E t =
      {σ : V → Fin d → F |
        (∀ v, σ v ∈ E) ∧ (∀ u v, T.Adj u v → σ u ⬝ᵥ σ v = t) ∧ Function.Injective σ}.ncard := by
  rw [prodTreeEmbeddingCount]

/-- Monotonicity of `distTreeMapCount` in `E₁ ⊆ E₂` for finite vertex types. -/
theorem distTreeMapCount_mono {V : Type*} [Finite V] {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) {E₁ E₂ : Finset (Fin d → F)} (h : E₁ ⊆ E₂) (t : F) :
    distTreeMapCount T E₁ t ≤ distTreeMapCount T E₂ t :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨fun v ↦ h (hx.1 v), hx.2⟩)
    ((finite_fun_mem_finset E₂).subset fun _ hx ↦ hx.1)

/-- Monotonicity of `prodTreeMapCount` in `E₁ ⊆ E₂` for finite vertex types. -/
theorem prodTreeMapCount_mono {V : Type*} [Finite V] {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) {E₁ E₂ : Finset (Fin d → F)} (h : E₁ ⊆ E₂) (t : F) :
    prodTreeMapCount T E₁ t ≤ prodTreeMapCount T E₂ t :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨fun v ↦ h (hx.1 v), hx.2⟩)
    ((finite_fun_mem_finset E₂).subset fun _ hx ↦ hx.1)

private lemma ncard_inj_treeMapSet_empty_of_infinite {V α : Type*} (hV : ¬Finite V)
    (E : Finset α) (P : (V → α) → Prop) :
    {σ : V → α | (∀ v, σ v ∈ E) ∧ P σ ∧ Function.Injective σ}.ncard = 0 := by
  rw [show {σ : V → α | (∀ v, σ v ∈ E) ∧ P σ ∧ Function.Injective σ} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨hσ, _, hinj⟩ ↦ hV <|
      Finite.of_injective (fun v ↦ (⟨σ v, hσ v⟩ : ↥E)) fun _ _ h ↦ hinj (congrArg Subtype.val h),
    Set.ncard_empty]

private lemma ncard_inj_mono_aux {V α : Type*} {E₁ E₂ : Finset α} (h : E₁ ⊆ E₂)
    (P : (V → α) → Prop) :
    {σ : V → α | (∀ v, σ v ∈ E₁) ∧ P σ ∧ Function.Injective σ}.ncard ≤
      {σ : V → α | (∀ v, σ v ∈ E₂) ∧ P σ ∧ Function.Injective σ}.ncard := by
  by_cases hV : Finite V
  · exact Set.ncard_le_ncard (fun _ hx ↦ ⟨fun v ↦ h (hx.1 v), hx.2⟩)
      ((finite_fun_mem_finset E₂).subset fun _ hx ↦ hx.1)
  · rw [ncard_inj_treeMapSet_empty_of_infinite hV]; exact Nat.zero_le _

/-- Monotonicity of `distTreeEmbeddingCount` in `E₁ ⊆ E₂`. -/
theorem distTreeEmbeddingCount_mono {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) {E₁ E₂ : Finset (Fin d → F)} (h : E₁ ⊆ E₂) (t : F) :
    distTreeEmbeddingCount T E₁ t ≤ distTreeEmbeddingCount T E₂ t := ncard_inj_mono_aux h _

/-- Monotonicity of `prodTreeEmbeddingCount` in `E₁ ⊆ E₂`. -/
theorem prodTreeEmbeddingCount_mono {V : Type*} {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) {E₁ E₂ : Finset (Fin d → F)} (h : E₁ ⊆ E₂) (t : F) :
    prodTreeEmbeddingCount T E₁ t ≤ prodTreeEmbeddingCount T E₂ t := ncard_inj_mono_aux h _

private lemma ncard_inj_le_aux {V α : Type*} (E : Finset α) (P : (V → α) → Prop) :
    {σ : V → α | (∀ v, σ v ∈ E) ∧ P σ ∧ Function.Injective σ}.ncard ≤
      {σ : V → α | (∀ v, σ v ∈ E) ∧ P σ}.ncard := by
  by_cases hV : Finite V
  · exact Set.ncard_le_ncard (fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
      ((finite_fun_mem_finset E).subset fun _ hx ↦ hx.1)
  · rw [ncard_inj_treeMapSet_empty_of_infinite hV]; exact Nat.zero_le _

/-- Every embedding of `T` into `distGraph E t` is a tree homomorphism (`n_T ≤ n_T^*`). -/
theorem distTreeEmbeddingCount_le_distTreeMapCount {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    distTreeEmbeddingCount T E t ≤ distTreeMapCount T E t := ncard_inj_le_aux E _

/-- Every embedding of `T` into `prodSimpleGraph E t` is a tree map (`n_T ≤ n_T^*`). -/
theorem prodTreeEmbeddingCount_le_prodTreeMapCount {V : Type*} {F : Type*} [Semiring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    prodTreeEmbeddingCount T E t ≤ prodTreeMapCount T E t := ncard_inj_le_aux E _

/-- When `t ≠ 0`, `distTreeMapCount T E t` equals `Nat.card (T →g distGraph E t)`. -/
theorem distTreeMapCount_eq_natCard_hom {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) {t : F} (ht : t ≠ 0) :
    distTreeMapCount T E t = Nat.card (T →g distGraph E t) := by
  rw [distTreeMapCount_def, Set.ncard_ofPred]
  exact Nat.card_congr
    { toFun := fun σ ↦ ⟨fun v ↦ ⟨σ.1 v, σ.2.1 v⟩,
        fun {_ _} huv ↦ (distGraph_adj_iff_sqDist_eq ht).mpr (σ.2.2 _ _ huv)⟩
      invFun := fun f ↦ ⟨fun v ↦ (f v).1, fun v ↦ (f v).2,
        fun _ _ huv ↦ (distGraph_adj_iff_sqDist_eq ht).mp (f.map_adj huv)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

private lemma ncard_inj_treeMapSet_eq_natCard {V α : Type*} (T : SimpleGraph V) (E : Finset α)
    (R : α → α → Prop) (G : SimpleGraph ↥E) (hG : ∀ {a b : ↥E}, G.Adj a b ↔ a ≠ b ∧ R a.1 b.1) :
    {σ : V → α | (∀ v, σ v ∈ E) ∧ (∀ u v, T.Adj u v → R (σ u) (σ v)) ∧
        Function.Injective σ}.ncard = Nat.card {f : T →g G // Function.Injective f} := by
  rw [Set.ncard_ofPred]
  exact Nat.card_congr
    { toFun := fun σ ↦
        ⟨⟨fun v ↦ ⟨σ.1 v, σ.2.1 v⟩, fun {u v} huv ↦ hG.mpr
          ⟨fun hEq ↦ T.ne_of_adj huv (σ.2.2.2 (congrArg Subtype.val hEq)), σ.2.2.1 u v huv⟩⟩,
          fun _ _ h ↦ σ.2.2.2 (congrArg Subtype.val h)⟩
      invFun := fun f ↦ ⟨fun v ↦ (f.1 v).1, fun v ↦ (f.1 v).2,
        fun _ _ huv ↦ (hG.mp (f.1.map_adj huv)).2, fun _ _ h ↦ f.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl) }

/-- `distTreeEmbeddingCount T E t` equals `Nat.card {f : T →g distGraph E t // Injective f}`. -/
theorem distTreeEmbeddingCount_eq_natCard_injHom {V : Type*} {F : Type*} [Ring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    distTreeEmbeddingCount T E t = Nat.card {f : T →g distGraph E t // Function.Injective f} :=
  ncard_inj_treeMapSet_eq_natCard T E (fun x y ↦ sqDist x y = t) (distGraph E t) distGraph_adj

/-- `prodTreeEmbeddingCount T E t` equals
`Nat.card {f : T →g prodSimpleGraph E t // Function.Injective f}`. -/
theorem prodTreeEmbeddingCount_eq_natCard_injHom {V : Type*} {F : Type*} [CommSemiring F] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (Fin d → F)) (t : F) :
    prodTreeEmbeddingCount T E t =
      Nat.card {f : T →g prodSimpleGraph E t // Function.Injective f} :=
  ncard_inj_treeMapSet_eq_natCard T E (fun x y ↦ x ⬝ᵥ y = t) (prodSimpleGraph E t)
    prodSimpleGraph_adj

/-- Number $G_T$ of simple graphs `H` on `V` containing `T` as a spanning subgraph (`T ≤ H`). -/
noncomputable def spanningSupergraphCount {V : Type*} (T : SimpleGraph V) : ℕ :=
  {H : SimpleGraph V | T ≤ H}.ncard

theorem spanningSupergraphCount_def {V : Type*} (T : SimpleGraph V) :
    spanningSupergraphCount T = {H : SimpleGraph V | T ≤ H}.ncard := by
  rw [spanningSupergraphCount]

/-- Exact spanning-supergraph count $G_T = 2^{\binom{r + 1}{2} - r}$ (`main.tex:912`). -/
theorem spanningSupergraphCount_eq {V : Type*} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (hV : Fintype.card V = r + 1) (hT : T.IsTree) :
    spanningSupergraphCount T = 2 ^ ((r + 1).choose 2 - r) := by
  classical
  let K : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset \ T.edgeFinset
  have hdisj : ∀ H : SimpleGraph V, Disjoint H.edgeSet Sym2.diagSet := fun H ↦
    Set.subset_compl_iff_disjoint_right.mp H.edgeSet_subset_compl_diagSet
  let e : {H : SimpleGraph V // T ≤ H} ≃ ↥K.powerset :=
    { toFun := fun H ↦ ⟨H.1.edgeFinset \ T.edgeFinset, Finset.mem_powerset.mpr fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ?_, hx.2⟩
        have hxe := SimpleGraph.mem_edgeFinset.mp hx.1
        induction x using Sym2.ind with | _ u v => exact H.1.ne_of_adj hxe⟩
      invFun := fun A ↦ ⟨T ⊔ SimpleGraph.fromEdgeSet (A.1 : Set (Sym2 V)), le_sup_left⟩
      left_inv := fun H ↦ Subtype.ext <| SimpleGraph.edgeSet_inj.mp <| by
        change (T ⊔ SimpleGraph.fromEdgeSet
          ((H.1.edgeFinset \ T.edgeFinset : Finset _) : Set _)).edgeSet = _
        rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, Finset.coe_sdiff,
          SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset,
          ((hdisj H.1).mono_left Set.sdiff_subset).sdiff_eq_left]
        exact Set.union_sdiff_cancel (SimpleGraph.edgeSet_subset_edgeSet.mpr H.2)
      right_inv := fun A ↦ Subtype.ext <| Finset.coe_injective <| by
        have hA := Finset.mem_powerset.mp A.2
        have h1 : Disjoint (A.1 : Set (Sym2 V)) Sym2.diagSet := (hdisj ⊤).mono_left fun x hx ↦
          SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hA hx)).1
        have h2 : Disjoint (A.1 : Set (Sym2 V)) T.edgeSet := Set.disjoint_left.mpr fun x hx hxT ↦
          (Finset.mem_sdiff.mp (hA hx)).2 (SimpleGraph.mem_edgeFinset.mpr hxT)
        dsimp only; rw [Finset.coe_sdiff, SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset,
          SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
          h1.sdiff_eq_left, Set.union_sdiff_left, h2.sdiff_eq_left] }
  have hK : K.card = (r + 1).choose 2 - r := by
    have hT_sub : T.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := fun _ hx ↦
      SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_subset_edgeSet.mpr le_top (SimpleGraph.mem_edgeFinset.mp hx))
    have hc := hT.card_edgeFinset
    rw [Finset.card_sdiff_of_subset hT_sub,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV]; omega
  rw [spanningSupergraphCount_def, Set.ncard_ofPred, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset, hK]

/-- **Cayley's formula** for `r ≥ 1`: there are `(r + 1) ^ (r - 1)` labeled trees on
`Fin (r + 1)`. -/
theorem ncard_labeledTree_eq {r : ℕ} (_hr : 1 ≤ r) :
    {T : SimpleGraph (Fin (r + 1)) | T.IsTree}.ncard = (r + 1) ^ (r - 1) := by
  rw [Set.ncard_ofPred, SimpleGraph.natCard_isTree (Fin (r + 1)), Nat.card_eq_fintype_card,
    Fintype.card_fin]; rfl

/-- Every tree `T` on a finite vertex type `V` with `2 ≤ Nat.card V` has a leaf distinct from
any given vertex `root : V`. -/
theorem exists_leaf_ne_of_isTree {V : Type*} [Finite V] (hV : 2 ≤ Nat.card V)
    {T : SimpleGraph V} (hT : T.IsTree) (root : V) :
    ∃ u : V, u ≠ root ∧ (T.neighborSet u).ncard = 1 := by
  let _ := Fintype.ofFinite V; classical
  have hcard : 2 ≤ Fintype.card V := by simpa only [Nat.card_eq_fintype_card] using hV
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hno; push Not at hno
  have hsum_ge : Fintype.card V - 1 ≤ ∑ u : V, ((T.neighborSet u).ncard - 1) := calc
    Fintype.card V - 1 = ∑ _u ∈ (Finset.univ : Finset V).erase root, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ]
    _ ≤ ∑ u ∈ (Finset.univ : Finset V).erase root, ((T.neighborSet u).ncard - 1) :=
        Finset.sum_le_sum fun u hu ↦ by
          have := hT.pos_ncard_neighborSet u; have := hno u (Finset.mem_erase.mp hu).1; omega
    _ ≤ ∑ u : V, ((T.neighborSet u).ncard - 1) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hsum_eq := hT.sum_ncard_neighborSet_sub_one; omega

/-- Every tree `T` on a finite vertex type `V` with `2 ≤ Nat.card V` has a leaf. -/
theorem exists_leaf_of_isTree {V : Type*} [Finite V] (hV : 2 ≤ Nat.card V)
    {T : SimpleGraph V} (hT : T.IsTree) : ∃ v : V, (T.neighborSet v).ncard = 1 :=
  let ⟨u, _, hu⟩ := exists_leaf_ne_of_isTree hV hT hT.connected.nonempty.some; ⟨u, hu⟩

end TreeCountsAndCayley

end Papers.arxiv_2101_00748
