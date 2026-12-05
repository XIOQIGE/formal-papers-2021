/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13563.Prelims

/-!
# First-Order Extension of $d_a$-Isometries on Weighted Hilbert Spaces

This module formalizes the unboundedness remark at the start of Section 3 and the entire
first-order extension construction of Section 4 of Soon-Mo Jung, *"Extension of isometries in
real Hilbert spaces"* (`arXiv:2112.13563v1`).

Given a subset $E \subseteq M_a$, a base point $p \in E$, and a $d_a$-isometry $f$ on $E$,
we prove inner-product and partial-sum norm preservation for the translated map
$T_{-f(p)} \circ f \circ T_p$, establish convergence and representation-independence for the
image partial sums of any $u \in \mathrm{GS}(E, p)$, define the canonical first-order
extension `firstOrderExt E p f`, and prove that it extends $f$ to a $d_a$-isometry on
$\mathrm{GS}(E, p)$ whose shifted counterpart is a linear isometry on `genSpanSubmodule E p hp`.

## Main declarations

* `Papers.arxiv_2112_13563.not_isBounded_genSpan`,
  `Papers.arxiv_2112_13563.ssubset_genSpan`:
  unboundedness of $\mathrm{GS}(E, p)$ and proper inclusion $E \subset \mathrm{GS}(E, p)$ for
  bounded nontrivial $E$.
* `Papers.arxiv_2112_13563.inner_translatedMap_eq_of_isDaIsometryOn`,
  `Papers.arxiv_2112_13563.genSpanPartialSum`,
  `Papers.arxiv_2112_13563.genSpanPartialSumImage`,
  `Papers.arxiv_2112_13563.inner_genSpanPartialSum_image`,
  `Papers.arxiv_2112_13563.norm_sq_sub_genSpanPartialSum_image`,
  `Papers.arxiv_2112_13563.norm_sq_Ico_genSpanPartialSum_image`,
  `Papers.arxiv_2112_13563.exists_tendsto_genSpanRep_image`,
  `Papers.arxiv_2112_13563.inner_eq_of_tendsto_genSpanRep_image`:
  inner-product preservation, finite-sum norm preservation, Cauchy convergence, and limit
  inner-product identities for image partial sums.
* `Papers.arxiv_2112_13563.firstOrderExt_well_defined`,
  `Papers.arxiv_2112_13563.existsUnique_firstOrderExtShift`,
  `Papers.arxiv_2112_13563.firstOrderExt`,
  `Papers.arxiv_2112_13563.tendsto_firstOrderExt_of_isGenSpanRep`,
  `Papers.arxiv_2112_13563.firstOrderExt_eq_of_tendsto`,
  `Papers.arxiv_2112_13563.firstOrderExt_apply_of_mem`,
  `Papers.arxiv_2112_13563.firstOrderExt_eq_of_mem`,
  `Papers.arxiv_2112_13563.firstOrderExt_self`:
  well-definedness and specification API for the first-order extension.
* `Papers.arxiv_2112_13563.inner_translated_firstOrderExt_eq`,
  `Papers.arxiv_2112_13563.isDaIsometryOn_firstOrderExt`,
  `Papers.arxiv_2112_13563.firstOrderExt_translated_linear`,
  `Papers.arxiv_2112_13563.firstOrderExt_translated_add`,
  `Papers.arxiv_2112_13563.firstOrderExt_translated_smul`,
  `Papers.arxiv_2112_13563.firstOrderExtLinearIsometry`,
  `Papers.arxiv_2112_13563.continuousOn_firstOrderExt`,
  `Papers.arxiv_2112_13563.firstOrderExt_linear_extension_thm`:
  inner-product preservation, $d_a$-isometry, linearity on `genSpanSubmodule`, continuity,
  and bundled linear isometry structure.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Section 3 remark & Section 4):
  - Section 3 remark (`lines 431–437`): `not_isBounded_genSpan`, `ssubset_genSpan`
  - `lem:new2` (generalized to `IsDaIsometryOn`): `inner_translatedMap_eq_of_isDaIsometryOn`
  - `def:ext`: `firstOrderExt`, `tendsto_firstOrderExt_of_isGenSpanRep`,
    `firstOrderExt_eq_of_tendsto`
  - `eq:2020-1-10`: `norm_sq_sub_genSpanPartialSum_image`, `norm_sq_Ico_genSpanPartialSum_image`
  - `lem:3.2`: `exists_tendsto_genSpanRep_image`, `inner_eq_of_tendsto_genSpanRep_image`,
    `firstOrderExt_well_defined`, `existsUnique_firstOrderExtShift`
  - `eq:2018-9-28`: `inner_translated_firstOrderExt_eq`
  - `thm:new3`: `isDaIsometryOn_firstOrderExt`, `firstOrderExt_translated_linear`,
    `firstOrderExt_translated_add`, `firstOrderExt_translated_smul`,
    `firstOrderExtLinearIsometry`, `firstOrderExt_eq_of_mem`, `firstOrderExt_linear_extension_thm`

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-! ### Section 1: Unboundedness and proper inclusion of $\mathrm{GS}(E, p)$ -/

section Unbounded

/-- If `E` contains at least two points and `p ∈ E`, then `genSpan E p` is unbounded. -/
theorem not_isBounded_genSpan {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hE : E.Nontrivial) (hp : p ∈ E) : ¬ Bornology.IsBounded (genSpan E p) := by
  intro hB
  obtain ⟨x, hx, hxp⟩ := hE.exists_ne p
  have hnorm : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have hx_sub : x - p ∈ genSpanSubmodule E p hp :=
    (mem_genSpan_iff_sub_mem hp x).mp (subset_genSpan hp hx)
  rw [Metric.isBounded_iff] at hB
  obtain ⟨C, hC⟩ := hB
  let α : ℝ := (max C 0 + 1) / ‖x - p‖
  have hα_pos : 0 < α := by positivity
  have hmem : p + α • (x - p) ∈ genSpan E p :=
    (mem_genSpanSubmodule_iff hp (α • (x - p))).mp ((genSpanSubmodule E p hp).smul_mem α hx_sub)
  have hle : dist (p + α • (x - p)) p ≤ C := hC hmem (mem_genSpan_self hp)
  have hdist : dist (p + α • (x - p)) p = max C 0 + 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le]
    dsimp only [α]
    exact div_mul_cancel₀ _ hnorm.ne'
  rw [hdist] at hle
  linarith [le_max_left C 0]

/-- If `E` is bounded, nontrivial, and `p ∈ E`, then `E` is a proper subset of `genSpan E p`. -/
theorem ssubset_genSpan {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hB : Bornology.IsBounded E) (hE : E.Nontrivial) (hp : p ∈ E) :
    E ⊂ genSpan E p :=
  ⟨subset_genSpan hp, fun hsub ↦ not_isBounded_genSpan hE hp (hB.subset hsub)⟩

end Unbounded

/-! ### Section 2: Inner-product preservation and finite partial-sum identities -/

section PartialSums

/-- Inner-product preservation for `T_{-f(p)} ∘ f ∘ T_p` on $E - p$ under `IsDaIsometryOn`. -/
theorem inner_translatedMap_eq_of_isDaIsometryOn {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {x y : MaSpace a ha} (hx : x ∈ E) (hy : y ∈ E) :
    ⟪(translation (-f p) ∘ f ∘ translation p) (x - p),
      (translation (-f p) ∘ f ∘ translation p) (y - p)⟫_ℝ = ⟪x - p, y - p⟫_ℝ := by
  let s : Set (MaSpace a ha) := {u | u + p ∈ E}
  let g : MaSpace a ha → MaSpace a ha := translation (-f p) ∘ f ∘ translation p
  have h0 : (0 : MaSpace a ha) ∈ s := by simpa [s] using hp
  have hg0 : g 0 = 0 := by simp [g, translation_apply]
  have hg : ∀ u ∈ s, ∀ v ∈ s, dist (g u) (g v) = dist u v := by
    intro u hu v hv
    simp only [g, Function.comp_apply, translation_apply, dist_eq_norm]
    have hsub : (f (u + p) + -f p) - (f (v + p) + -f p) = f (u + p) - f (v + p) := by abel
    have hsub' : (u + p) - (v + p) = u - v := by abel
    rw [hsub, ← dist_eq_norm, hf (u + p) hu (v + p) hv, dist_eq_norm, hsub']
  have hxs : x - p ∈ s := by simpa [s] using hx
  have hys : y - p ∈ s := by simpa [s] using hy
  exact TauCeti.real_inner_map_map_of_dist_map_eq h0 hg0 hg hxs hys

/-- Finite double partial sum `∑ i, ∑ j < N, α i j • (xRep i j - p)` of a shifted series. -/
abbrev genSpanPartialSum (p : MaSpace a ha) {m : ℕ}
    (xRep : Fin (m + 1) → ℕ → MaSpace a ha) (α : Fin (m + 1) → ℕ → ℝ) (N : ℕ) :
    MaSpace a ha :=
  ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p)

/-- Image of a finite double partial sum under `T_{-f(p)} ∘ f ∘ T_p`. -/
abbrev genSpanPartialSumImage (p : MaSpace a ha) (f : MaSpace a ha → MaSpace a ha) {m : ℕ}
    (xRep : Fin (m + 1) → ℕ → MaSpace a ha) (α : Fin (m + 1) → ℕ → ℝ) (N : ℕ) :
    MaSpace a ha :=
  ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
    α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p)

private lemma inner_doubleSum_eq {E : Set (MaSpace a ha)} {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometryOn E f) {p : MaSpace a ha} (hp : p ∈ E) {m₁ m₂ : ℕ}
    (s₁ s₂ : Finset ℕ) {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha} (hx₁ : ∀ i j, x₁ i j ∈ E)
    (α₁ : Fin (m₁ + 1) → ℕ → ℝ) {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha}
    (hx₂ : ∀ i j, x₂ i j ∈ E) (α₂ : Fin (m₂ + 1) → ℕ → ℝ) :
    ⟪∑ i : Fin (m₁ + 1), ∑ j ∈ s₁,
        α₁ i j • (translation (-f p) ∘ f ∘ translation p) (x₁ i j - p),
      ∑ k : Fin (m₂ + 1), ∑ l ∈ s₂,
        α₂ k l • (translation (-f p) ∘ f ∘ translation p) (x₂ k l - p)⟫_ℝ =
      ⟪∑ i : Fin (m₁ + 1), ∑ j ∈ s₁, α₁ i j • (x₁ i j - p),
        ∑ k : Fin (m₂ + 1), ∑ l ∈ s₂, α₂ k l • (x₂ k l - p)⟫_ℝ := by
  simp only [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_translatedMap_eq_of_isDaIsometryOn hf hp (hx₁ i j) (hx₂ k l)]

private lemma norm_sq_sub_eq_of_inner_eq {a₁ a₂ b₁ b₂ : MaSpace a ha}
    (h₁₁ : ⟪a₁, a₁⟫_ℝ = ⟪b₁, b₁⟫_ℝ) (h₁₂ : ⟪a₁, a₂⟫_ℝ = ⟪b₁, b₂⟫_ℝ)
    (h₂₂ : ⟪a₂, a₂⟫_ℝ = ⟪b₂, b₂⟫_ℝ) :
    ‖a₁ - a₂‖ ^ 2 = ‖b₁ - b₂‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq a₁,
    ← real_inner_self_eq_norm_sq a₂, ← real_inner_self_eq_norm_sq b₁,
    ← real_inner_self_eq_norm_sq b₂, h₁₁, h₁₂, h₂₂]

private lemma finset_sum_range_sub_eq_Ico {m : ℕ} (v : Fin (m + 1) → ℕ → MaSpace a ha)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑ i : Fin (m + 1), ∑ j ∈ Finset.range n₂, v i j) -
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.range n₁, v i j) =
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ico n₁ n₂, v i j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico (v i) hn, add_sub_cancel_left]

/-- Inner product of two image partial sums equals the inner product of the original partial
sums. -/
theorem inner_genSpanPartialSum_image {E : Set (MaSpace a ha)} {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometryOn E f) {p : MaSpace a ha} (hp : p ∈ E) {m₁ m₂ : ℕ} (N₁ N₂ : ℕ)
    {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha} (hx₁ : ∀ i j, x₁ i j ∈ E)
    (α₁ : Fin (m₁ + 1) → ℕ → ℝ) {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha}
    (hx₂ : ∀ i j, x₂ i j ∈ E) (α₂ : Fin (m₂ + 1) → ℕ → ℝ) :
    ⟪genSpanPartialSumImage p f x₁ α₁ N₁, genSpanPartialSumImage p f x₂ α₂ N₂⟫_ℝ =
      ⟪genSpanPartialSum p x₁ α₁ N₁, genSpanPartialSum p x₂ α₂ N₂⟫_ℝ :=
  inner_doubleSum_eq hf hp (Finset.range N₁) (Finset.range N₂) hx₁ α₁ hx₂ α₂

/-- Squared norm of the difference of two image partial sums equals that of the original partial
sums. -/
theorem norm_sq_sub_genSpanPartialSum_image {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {m₁ m₂ : ℕ} (N₁ N₂ : ℕ)
    {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha} (hx₁ : ∀ i j, x₁ i j ∈ E)
    (α₁ : Fin (m₁ + 1) → ℕ → ℝ) {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha}
    (hx₂ : ∀ i j, x₂ i j ∈ E) (α₂ : Fin (m₂ + 1) → ℕ → ℝ) :
    ‖genSpanPartialSumImage p f x₁ α₁ N₁ - genSpanPartialSumImage p f x₂ α₂ N₂‖ ^ 2 =
      ‖genSpanPartialSum p x₁ α₁ N₁ - genSpanPartialSum p x₂ α₂ N₂‖ ^ 2 :=
  norm_sq_sub_eq_of_inner_eq
    (inner_genSpanPartialSum_image hf hp N₁ N₁ hx₁ α₁ hx₁ α₁)
    (inner_genSpanPartialSum_image hf hp N₁ N₂ hx₁ α₁ hx₂ α₂)
    (inner_genSpanPartialSum_image hf hp N₂ N₂ hx₂ α₂ hx₂ α₂)

/-- Rewriting a difference of partial sums as a tail sum over `Finset.Ico n₁ n₂`. -/
theorem genSpanPartialSum_sub_eq_Ico (p : MaSpace a ha) {m : ℕ}
    (xRep : Fin (m + 1) → ℕ → MaSpace a ha) (α : Fin (m + 1) → ℕ → ℝ) {n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) :
    genSpanPartialSum p xRep α n₂ - genSpanPartialSum p xRep α n₁ =
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ico n₁ n₂, α i j • (xRep i j - p) :=
  finset_sum_range_sub_eq_Ico (fun i j ↦ α i j • (xRep i j - p)) hn

/-- Rewriting a difference of image partial sums as a tail sum over `Finset.Ico n₁ n₂`. -/
theorem genSpanPartialSumImage_sub_eq_Ico (p : MaSpace a ha)
    (f : MaSpace a ha → MaSpace a ha) {m : ℕ} (xRep : Fin (m + 1) → ℕ → MaSpace a ha)
    (α : Fin (m + 1) → ℕ → ℝ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    genSpanPartialSumImage p f xRep α n₂ - genSpanPartialSumImage p f xRep α n₁ =
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ico n₁ n₂,
        α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p) :=
  finset_sum_range_sub_eq_Ico
    (fun i j ↦ α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p)) hn

/-- Squared norm identity for tail partial sums over `Finset.Ico n₁ n₂` when `n₁ ≤ n₂`. -/
theorem norm_sq_Ico_genSpanPartialSum_image {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {m : ℕ} {xRep : Fin (m + 1) → ℕ → MaSpace a ha}
    (hx : ∀ i j, xRep i j ∈ E) (α : Fin (m + 1) → ℕ → ℝ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    ‖genSpanPartialSumImage p f xRep α n₂ - genSpanPartialSumImage p f xRep α n₁‖ ^ 2 =
      ‖∑ i : Fin (m + 1), ∑ j ∈ Finset.Ico n₁ n₂, α i j • (xRep i j - p)‖ ^ 2 := by
  rw [genSpanPartialSumImage_sub_eq_Ico p f xRep α hn, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact inner_doubleSum_eq hf hp (Finset.Ico n₁ n₂) (Finset.Ico n₁ n₂) hx α hx α

/-- Squared norm identity for any `Finset.Ico n₁ n₂` image sum vs. source sum. -/
theorem norm_sq_Ico_eq {E : Set (MaSpace a ha)} {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometryOn E f) {p : MaSpace a ha} (hp : p ∈ E) {m : ℕ}
    {xRep : Fin (m + 1) → ℕ → MaSpace a ha} (hx : ∀ i j, xRep i j ∈ E)
    (α : Fin (m + 1) → ℕ → ℝ) (n₁ n₂ : ℕ) :
    ‖∑ i : Fin (m + 1), ∑ j ∈ Finset.Ico n₁ n₂,
        α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p)‖ ^ 2 =
      ‖∑ i : Fin (m + 1), ∑ j ∈ Finset.Ico n₁ n₂, α i j • (xRep i j - p)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact inner_doubleSum_eq hf hp (Finset.Ico n₁ n₂) (Finset.Ico n₁ n₂) hx α hx α

/-- Image partial sums of any `IsGenSpanRep` form a Cauchy sequence and converge in `MaSpace`. -/
theorem exists_tendsto_genSpanRep_image {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {m : ℕ} {xRep : Fin (m + 1) → ℕ → MaSpace a ha} {α : Fin (m + 1) → ℕ → ℝ}
    {v : MaSpace a ha} (hrep : IsGenSpanRep E p m xRep α v) :
    ∃ w : MaSpace a ha,
      Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f xRep α N) atTop (nhds w) := by
  have hcauchy : CauchySeq (fun N : ℕ ↦ genSpanPartialSum p xRep α N) := hrep.2.cauchySeq
  have hcauchy_img : CauchySeq (fun N : ℕ ↦ genSpanPartialSumImage p f xRep α N) := by
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    have hsq : ‖genSpanPartialSumImage p f xRep α n₁ - genSpanPartialSumImage p f xRep α n₂‖ ^ 2 =
        ‖genSpanPartialSum p xRep α n₁ - genSpanPartialSum p xRep α n₂‖ ^ 2 :=
      norm_sq_sub_genSpanPartialSum_image hf hp n₁ n₂ hrep.1 α hrep.1 α
    have hnorm :
        ‖genSpanPartialSumImage p f xRep α n₁ - genSpanPartialSumImage p f xRep α n₂‖ =
          ‖genSpanPartialSum p xRep α n₁ - genSpanPartialSum p xRep α n₂‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [dist_eq_norm, hnorm, ← dist_eq_norm]
    exact hN n₁ hn₁ n₂ hn₂
  exact cauchySeq_tendsto_of_complete hcauchy_img

/-- Limits of image partial sums preserve inner products with respect to the source limits. -/
theorem inner_eq_of_tendsto_genSpanRep_image {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {m₁ m₂ : ℕ} {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha}
    {α₁ : Fin (m₁ + 1) → ℕ → ℝ} {v₁ w₁ : MaSpace a ha}
    (h₁ : IsGenSpanRep E p m₁ x₁ α₁ v₁)
    (hw₁ : Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f x₁ α₁ N) atTop (nhds w₁))
    {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha} {α₂ : Fin (m₂ + 1) → ℕ → ℝ} {v₂ w₂ : MaSpace a ha}
    (h₂ : IsGenSpanRep E p m₂ x₂ α₂ v₂)
    (hw₂ : Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f x₂ α₂ N) atTop (nhds w₂)) :
    ⟪w₁, w₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ := by
  have hlim_img :
      Tendsto (fun N : ℕ ↦
          ⟪genSpanPartialSumImage p f x₁ α₁ N, genSpanPartialSumImage p f x₂ α₂ N⟫_ℝ)
        atTop (nhds ⟪w₁, w₂⟫_ℝ) :=
    hw₁.inner hw₂
  have hlim_src :
      Tendsto (fun N : ℕ ↦
          ⟪genSpanPartialSum p x₁ α₁ N, genSpanPartialSum p x₂ α₂ N⟫_ℝ)
        atTop (nhds ⟪v₁, v₂⟫_ℝ) :=
    h₁.2.inner h₂.2
  have heq :
      (fun N : ℕ ↦
          ⟪genSpanPartialSumImage p f x₁ α₁ N, genSpanPartialSumImage p f x₂ α₂ N⟫_ℝ) =
        fun N : ℕ ↦ ⟪genSpanPartialSum p x₁ α₁ N, genSpanPartialSum p x₂ α₂ N⟫_ℝ := by
    funext N
    exact inner_genSpanPartialSum_image hf hp N N h₁.1 α₁ h₂.1 α₂
  rw [heq] at hlim_img
  exact tendsto_nhds_unique hlim_img hlim_src

/-- Squared norm of the difference of two image series limits equals that of their source
limits. -/
theorem norm_sq_sub_eq_of_tendsto_genSpanRep_image {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {m₁ m₂ : ℕ} {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha}
    {α₁ : Fin (m₁ + 1) → ℕ → ℝ} {v₁ w₁ : MaSpace a ha}
    (h₁ : IsGenSpanRep E p m₁ x₁ α₁ v₁)
    (hw₁ : Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f x₁ α₁ N) atTop (nhds w₁))
    {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha} {α₂ : Fin (m₂ + 1) → ℕ → ℝ} {v₂ w₂ : MaSpace a ha}
    (h₂ : IsGenSpanRep E p m₂ x₂ α₂ v₂)
    (hw₂ : Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f x₂ α₂ N) atTop (nhds w₂)) :
    ‖w₁ - w₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 :=
  norm_sq_sub_eq_of_inner_eq
    (inner_eq_of_tendsto_genSpanRep_image hf hp h₁ hw₁ h₁ hw₁)
    (inner_eq_of_tendsto_genSpanRep_image hf hp h₁ hw₁ h₂ hw₂)
    (inner_eq_of_tendsto_genSpanRep_image hf hp h₂ hw₂ h₂ hw₂)

end PartialSums

/-! ### Section 3: Well-definedness and definition of `firstOrderExt` -/

section Definition

/-- Well-definedness of the first-order extension: if two `IsGenSpanRep` representations have
the same limit `v₁ = v₂`, their image partial sums converge to the same limit `w₁ = w₂`. -/
theorem firstOrderExt_well_defined {E : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {p : MaSpace a ha}
    (hp : p ∈ E) {m₁ m₂ : ℕ} {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha}
    {α₁ : Fin (m₁ + 1) → ℕ → ℝ} {v₁ w₁ : MaSpace a ha}
    (h₁ : IsGenSpanRep E p m₁ x₁ α₁ v₁)
    (hw₁ : Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f x₁ α₁ N) atTop (nhds w₁))
    {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha} {α₂ : Fin (m₂ + 1) → ℕ → ℝ} {v₂ w₂ : MaSpace a ha}
    (h₂ : IsGenSpanRep E p m₂ x₂ α₂ v₂)
    (hw₂ : Tendsto (fun N : ℕ ↦ genSpanPartialSumImage p f x₂ α₂ N) atTop (nhds w₂))
    (hv : v₁ = v₂) : w₁ = w₂ := by
  have hsq : ‖w₁ - w₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 :=
    norm_sq_sub_eq_of_tendsto_genSpanRep_image hf hp h₁ hw₁ h₂ hw₂
  rw [hv, sub_self, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero] at hsq
  exact hsq

/-- For any `u ∈ genSpan E p`, there exists a unique shift limit `w` shared by the image
partial sums of every `IsGenSpanRep` representation of `u - p`. -/
theorem existsUnique_firstOrderExtShift {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u : MaSpace a ha} (hu : u ∈ genSpan E p) :
    ∃! w : MaSpace a ha, ∀ (m : ℕ) (xRep : Fin (m + 1) → ℕ → MaSpace a ha)
      (α : Fin (m + 1) → ℕ → ℝ), IsGenSpanRep E p m xRep α (u - p) →
        Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p))
          atTop (nhds w) := by
  rw [mem_genSpan_iff] at hu
  obtain ⟨m₀, x₀, α₀, h₀⟩ := hu
  obtain ⟨w, hw⟩ := exists_tendsto_genSpanRep_image hf hp h₀
  refine ⟨w, ?_, ?_⟩
  · intro m xRep α hrep
    obtain ⟨w', hw'⟩ := exists_tendsto_genSpanRep_image hf hp hrep
    have heq : w' = w := firstOrderExt_well_defined hf hp hrep hw' h₀ hw rfl
    rwa [← heq]
  · intro w' hw'
    exact tendsto_nhds_unique (hw' m₀ x₀ α₀ h₀) hw

/-- The canonical first-order extension $F : \mathrm{GS}(E, p) \to M_a$ of a $d_a$-isometry
`f` on `E` (totalized to `0` outside `u ∈ genSpan E p ∧ p ∈ E ∧ IsDaIsometryOn E f`). -/
def firstOrderExt (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (f : MaSpace a ha → MaSpace a ha) (u : MaSpace a ha) : MaSpace a ha :=
  @dite (MaSpace a ha) (u ∈ genSpan E p ∧ p ∈ E ∧ IsDaIsometryOn E f)
    (Classical.propDecidable _)
    (fun h ↦ f p + Classical.choose (existsUnique_firstOrderExtShift h.2.1 h.2.2 h.1).exists)
    (fun _ ↦ 0)

/-- Outside `u ∈ genSpan E p ∧ p ∈ E ∧ IsDaIsometryOn E f`, `firstOrderExt` defaults to `0`. -/
theorem firstOrderExt_eq_zero_of_not {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    {f : MaSpace a ha → MaSpace a ha} {u : MaSpace a ha}
    (h : ¬ (u ∈ genSpan E p ∧ p ∈ E ∧ IsDaIsometryOn E f)) :
    firstOrderExt E p f u = 0 := by
  rw [firstOrderExt]
  split_ifs
  rfl

/-- Outside `genSpan E p`, `firstOrderExt` defaults to `0`. -/
theorem firstOrderExt_eq_zero_of_notMem {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    {f : MaSpace a ha → MaSpace a ha} {u : MaSpace a ha} (hu : u ∉ genSpan E p) :
    firstOrderExt E p f u = 0 :=
  firstOrderExt_eq_zero_of_not fun h ↦ hu h.1

private lemma translated_sub_apply (g : MaSpace a ha → MaSpace a ha) (p q x : MaSpace a ha) :
    (translation (-q) ∘ g ∘ translation p) (x - p) = g x - q := by
  simp only [Function.comp_apply, translation_apply, sub_add_cancel]
  exact (sub_eq_add_neg (g x) q).symm

private lemma firstOrderExt_apply_of_mem_genSpan {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u : MaSpace a ha} (hu : u ∈ genSpan E p) :
    firstOrderExt E p f u =
      f p + Classical.choose (existsUnique_firstOrderExtShift hp hf hu).exists := by
  rw [firstOrderExt]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hu, hp, hf⟩)

/-- For any `IsGenSpanRep` representation of `u - p`, the image partial sums tend to the
translated first-order extension `(T_{-f(p)} ∘ F ∘ T_p)(u - p)`. -/
theorem tendsto_firstOrderExt_of_isGenSpanRep {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u : MaSpace a ha} {m : ℕ} {xRep : Fin (m + 1) → ℕ → MaSpace a ha}
    {α : Fin (m + 1) → ℕ → ℝ} (hrep : IsGenSpanRep E p m xRep α (u - p)) :
    Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p))
      atTop (nhds ((translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p))) := by
  have hu : u ∈ genSpan E p := (mem_genSpan_iff E p u).mpr ⟨m, xRep, α, hrep⟩
  let w := Classical.choose (existsUnique_firstOrderExtShift hp hf hu).exists
  have hspec := Classical.choose_spec (existsUnique_firstOrderExtShift hp hf hu).exists
  have hEq : (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p) = w := by
    rw [translated_sub_apply, firstOrderExt_apply_of_mem_genSpan hp hf hu]
    change (f p + w) - f p = w
    abel
  rw [hEq]
  exact hspec m xRep α hrep

/-- Equivalent form of `tendsto_firstOrderExt_of_isGenSpanRep` with limit `firstOrderExt E p f u
- f p`. -/
theorem tendsto_firstOrderExt_sub_of_isGenSpanRep {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u : MaSpace a ha} {m : ℕ} {xRep : Fin (m + 1) → ℕ → MaSpace a ha}
    {α : Fin (m + 1) → ℕ → ℝ} (hrep : IsGenSpanRep E p m xRep α (u - p)) :
    Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p))
      atTop (nhds (firstOrderExt E p f u - f p)) := by
  have h := tendsto_firstOrderExt_of_isGenSpanRep hp hf hrep
  rwa [translated_sub_apply] at h

/-- Identifying `(T_{-f(p)} ∘ F ∘ T_p)(u - p)` from any convergent image partial sum. -/
theorem translated_firstOrderExt_eq_of_tendsto {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u w : MaSpace a ha} {m : ℕ} {xRep : Fin (m + 1) → ℕ → MaSpace a ha}
    {α : Fin (m + 1) → ℕ → ℝ} (hrep : IsGenSpanRep E p m xRep α (u - p))
    (hw : Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p))
      atTop (nhds w)) :
    (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p) = w :=
  tendsto_nhds_unique (tendsto_firstOrderExt_of_isGenSpanRep hp hf hrep) hw

/-- Identifying `firstOrderExt E p f u = f p + w` from any convergent image partial sum. -/
theorem firstOrderExt_eq_of_tendsto {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u w : MaSpace a ha} {m : ℕ} {xRep : Fin (m + 1) → ℕ → MaSpace a ha}
    {α : Fin (m + 1) → ℕ → ℝ} (hrep : IsGenSpanRep E p m xRep α (u - p))
    (hw : Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-f p) ∘ f ∘ translation p) (xRep i j - p))
      atTop (nhds w)) :
    firstOrderExt E p f u = f p + w := by
  have h := translated_firstOrderExt_eq_of_tendsto hp hf hrep hw
  rw [translated_sub_apply] at h
  rw [← h]
  abel

private lemma tendsto_singleton_doubleSum (v : MaSpace a ha) :
    Tendsto (fun N : ℕ ↦ ∑ _ : Fin 1, ∑ j ∈ Finset.range N,
        (if j = 0 then (1 : ℝ) else 0) • (if j = 0 then v else 0))
      atTop (nhds v) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
  have hsplit : Finset.range N = insert 0 ((Finset.range N).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr hN)).symm
  rw [Fin.sum_univ_one, hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hrest : ∑ j ∈ (Finset.range N).erase 0,
      ((if j = 0 then (1 : ℝ) else 0) • (if j = 0 then v else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    simp [hj0]
  rw [hrest, add_zero]
  simp

private lemma isGenSpanRep_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {x : MaSpace a ha} (hx : x ∈ E) :
    IsGenSpanRep E p 0 (fun _ j ↦ if j = 0 then x else p)
      (fun _ j ↦ if j = 0 then 1 else 0) (x - p) := by
  refine ⟨fun _ j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hx
    · exact hp
  · have hterm :
        (fun N : ℕ ↦ ∑ i : Fin 1, ∑ j ∈ Finset.range N,
          (if j = 0 then (1 : ℝ) else 0) • ((if j = 0 then x else p) - p)) =
          fun N : ℕ ↦ ∑ _ : Fin 1, ∑ j ∈ Finset.range N,
            (if j = 0 then (1 : ℝ) else 0) • (if j = 0 then x - p else 0) := by
      funext N
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hterm]
    exact tendsto_singleton_doubleSum (x - p)

/-- On elements `x ∈ E`, `firstOrderExt E p f` agrees with `f`. -/
theorem firstOrderExt_apply_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) {x : MaSpace a ha}
    (hx : x ∈ E) : firstOrderExt E p f x = f x := by
  have hrep := isGenSpanRep_of_mem hp hx
  have hlim :
      Tendsto (fun N : ℕ ↦ ∑ i : Fin 1, ∑ j ∈ Finset.range N,
          (if j = 0 then (1 : ℝ) else 0) •
            (translation (-f p) ∘ f ∘ translation p) ((if j = 0 then x else p) - p))
        atTop (nhds (f x - f p)) := by
    have hterm :
        (fun N : ℕ ↦ ∑ i : Fin 1, ∑ j ∈ Finset.range N,
          (if j = 0 then (1 : ℝ) else 0) •
            (translation (-f p) ∘ f ∘ translation p) ((if j = 0 then x else p) - p)) =
          fun N : ℕ ↦ ∑ _ : Fin 1, ∑ j ∈ Finset.range N,
            (if j = 0 then (1 : ℝ) else 0) • (if j = 0 then f x - f p else 0) := by
      funext N
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [translated_sub_apply]
      · simp [translation_apply]
    rw [hterm]
    exact tendsto_singleton_doubleSum (f x - f p)
  rw [firstOrderExt_eq_of_tendsto hp hf hrep hlim]
  abel

/-- At the base point `p ∈ E`, `firstOrderExt E p f p = f p`. -/
theorem firstOrderExt_self {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    firstOrderExt E p f p = f p :=
  firstOrderExt_apply_of_mem hp hf hp

/-- `firstOrderExt E p f` extends `f` on `E`. -/
theorem firstOrderExt_eq_of_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    Set.EqOn (firstOrderExt E p f) f E :=
  fun _ hx ↦ firstOrderExt_apply_of_mem hp hf hx

end Definition

/-! ### Section 4: Linear isometric extension properties -/

section MainTheorem

/-- The translated first-order extension `T_{-f(p)} ∘ F ∘ T_p` preserves inner products on
$\mathrm{GS}(E, p) - p$. -/
theorem inner_translated_firstOrderExt_eq {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {u v : MaSpace a ha} (hu : u ∈ genSpan E p) (hv : v ∈ genSpan E p) :
    ⟪(translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p),
      (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (v - p)⟫_ℝ =
      ⟪u - p, v - p⟫_ℝ := by
  rw [mem_genSpan_iff] at hu hv
  obtain ⟨m₁, x₁, α₁, h₁⟩ := hu
  obtain ⟨m₂, x₂, α₂, h₂⟩ := hv
  exact inner_eq_of_tendsto_genSpanRep_image hf hp h₁
    (tendsto_firstOrderExt_of_isGenSpanRep hp hf h₁) h₂
    (tendsto_firstOrderExt_of_isGenSpanRep hp hf h₂)

/-- `firstOrderExt E p f` is a $d_a$-isometry on $\mathrm{GS}(E, p)$. -/
theorem isDaIsometryOn_firstOrderExt {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsDaIsometryOn (genSpan E p) (firstOrderExt E p f) := by
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm]
  have hsubF :
      firstOrderExt E p f u - firstOrderExt E p f v =
        (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p) -
          (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (v - p) := by
    rw [translated_sub_apply, translated_sub_apply]
    abel
  have hsubX : u - v = (u - p) - (v - p) := by abel
  have hsq : ‖firstOrderExt E p f u - firstOrderExt E p f v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [hsubF, hsubX]
    exact norm_sq_sub_eq_of_inner_eq
      (inner_translated_firstOrderExt_eq hp hf hu hu)
      (inner_translated_firstOrderExt_eq hp hf hu hv)
      (inner_translated_firstOrderExt_eq hp hf hv hv)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The translated map `T_{-f(p)} ∘ F ∘ T_p` is a $d_a$-isometry on `genSpanSubmodule E p hp`. -/
theorem isDaIsometryOn_translated_firstOrderExt {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsDaIsometryOn (genSpanSubmodule E p hp : Set (MaSpace a ha))
      (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) := by
  intro x hx y hy
  have hx' : p + x ∈ genSpan E p := (mem_genSpanSubmodule_iff hp x).mp hx
  have hy' : p + y ∈ genSpan E p := (mem_genSpanSubmodule_iff hp y).mp hy
  have hx_eq : (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) x =
      firstOrderExt E p f (p + x) - f p := by
    simpa [add_sub_cancel_left] using
      translated_sub_apply (firstOrderExt E p f) p (f p) (p + x)
  have hy_eq : (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) y =
      firstOrderExt E p f (p + y) - f p := by
    simpa [add_sub_cancel_left] using
      translated_sub_apply (firstOrderExt E p f) p (f p) (p + y)
  rw [hx_eq, hy_eq, dist_eq_norm, dist_eq_norm]
  have hsub : (firstOrderExt E p f (p + x) - f p) - (firstOrderExt E p f (p + y) - f p) =
      firstOrderExt E p f (p + x) - firstOrderExt E p f (p + y) := by abel
  have hsub' : x - y = (p + x) - (p + y) := by abel
  rw [hsub, hsub', ← dist_eq_norm, ← dist_eq_norm]
  exact isDaIsometryOn_firstOrderExt hp hf (p + x) hx' (p + y) hy'

/-- Explicit linear-combination identity for `T_{-f(p)} ∘ F ∘ T_p` on `GS(E, p) - p`. -/
theorem firstOrderExt_translated_linear {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    (α β : ℝ) {u v : MaSpace a ha} (hu : u ∈ genSpan E p) (hv : v ∈ genSpan E p) :
    (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (α • (u - p) + β • (v - p)) =
      α • (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p) +
        β • (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (v - p) := by
  let g := translation (-f p) ∘ firstOrderExt E p f ∘ translation p
  have hw_sub : α • (u - p) + β • (v - p) ∈ genSpanSubmodule E p hp :=
    (genSpanSubmodule E p hp).add_mem
      ((genSpanSubmodule E p hp).smul_mem α ((mem_genSpan_iff_sub_mem hp u).mp hu))
      ((genSpanSubmodule E p hp).smul_mem β ((mem_genSpan_iff_sub_mem hp v).mp hv))
  let w : MaSpace a ha := p + (α • (u - p) + β • (v - p))
  have hw : w ∈ genSpan E p := (mem_genSpanSubmodule_iff hp _).mp hw_sub
  have hw_eq : w - p = α • (u - p) + β • (v - p) := add_sub_cancel_left p _
  let d₁ : MaSpace a ha := g (w - p) - (α • g (u - p) + β • g (v - p))
  let d₂ : MaSpace a ha := (w - p) - (α • (u - p) + β • (v - p))
  have hinner : ⟪d₁, d₁⟫_ℝ = ⟪d₂, d₂⟫_ℝ := by
    simp only [d₁, d₂, g, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      inner_translated_firstOrderExt_eq hp hf hw hw,
      inner_translated_firstOrderExt_eq hp hf hw hu,
      inner_translated_firstOrderExt_eq hp hf hw hv,
      inner_translated_firstOrderExt_eq hp hf hu hw,
      inner_translated_firstOrderExt_eq hp hf hu hu,
      inner_translated_firstOrderExt_eq hp hf hu hv,
      inner_translated_firstOrderExt_eq hp hf hv hw,
      inner_translated_firstOrderExt_eq hp hf hv hu,
      inner_translated_firstOrderExt_eq hp hf hv hv]
    ring
  have hd₂ : d₂ = 0 := sub_eq_zero.mpr hw_eq
  rw [hd₂, inner_zero_left, inner_self_eq_zero] at hinner
  have hgoal : g (w - p) = α • g (u - p) + β • g (v - p) := sub_eq_zero.mp hinner
  dsimp only [g] at hgoal
  rwa [hw_eq] at hgoal

/-- Additivity of `T_{-f(p)} ∘ F ∘ T_p` on `genSpanSubmodule E p hp`. -/
theorem firstOrderExt_translated_add {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    {x y : MaSpace a ha} (hx : x ∈ genSpanSubmodule E p hp)
    (hy : y ∈ genSpanSubmodule E p hp) :
    (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (x + y) =
      (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) x +
        (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) y := by
  have hx' : p + x ∈ genSpan E p := (mem_genSpanSubmodule_iff hp x).mp hx
  have hy' : p + y ∈ genSpan E p := (mem_genSpanSubmodule_iff hp y).mp hy
  have h := firstOrderExt_translated_linear hp hf 1 1 hx' hy'
  simpa [add_sub_cancel_left] using h

/-- Scalar homogeneity of `T_{-f(p)} ∘ F ∘ T_p` on `genSpanSubmodule E p hp`. -/
theorem firstOrderExt_translated_smul {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f)
    (c : ℝ) {x : MaSpace a ha} (hx : x ∈ genSpanSubmodule E p hp) :
    (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (c • x) =
      c • (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) x := by
  have hx' : p + x ∈ genSpan E p := (mem_genSpanSubmodule_iff hp x).mp hx
  have h := firstOrderExt_translated_linear hp hf c 0 hx' (mem_genSpan_self hp)
  simpa [add_sub_cancel_left] using h

/-- `T_{-f(p)} ∘ F ∘ T_p` preserves `0`. -/
theorem firstOrderExt_translated_zero {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) 0 = 0 := by
  simp [Function.comp_apply, translation_apply, firstOrderExt_self hp hf]

/-- Bundled `IsLinearMap ℝ` predicate for `T_{-f(p)} ∘ F ∘ T_p` on `genSpanSubmodule E p hp`. -/
theorem firstOrderExt_translated_isLinearMap {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsLinearMap ℝ
      (fun x : genSpanSubmodule E p hp ↦
        (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) x.1) where
  map_add x y := firstOrderExt_translated_add hp hf x.2 y.2
  map_smul c x := firstOrderExt_translated_smul hp hf c x.2

/-- The shifted first-order extension `T_{-f(p)} ∘ F ∘ T_p` as a bundled `LinearIsometry`
from `genSpanSubmodule E p hp` into `MaSpace a ha`. -/
def firstOrderExtLinearIsometry (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E)
    (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f) :
    genSpanSubmodule E p hp →ₗᵢ[ℝ] MaSpace a ha where
  toFun x := firstOrderExt E p f (p + x.1) - f p
  map_add' x y := by
    have hadd := firstOrderExt_translated_add hp hf x.2 y.2
    have hx := translated_sub_apply (firstOrderExt E p f) p (f p) (p + x.1)
    have hy := translated_sub_apply (firstOrderExt E p f) p (f p) (p + y.1)
    have hxy := translated_sub_apply (firstOrderExt E p f) p (f p) (p + (x.1 + y.1))
    simp only [add_sub_cancel_left] at hx hy hxy
    simpa only [hx, hy, hxy, Submodule.coe_add] using hadd
  map_smul' c x := by
    have hsmul := firstOrderExt_translated_smul hp hf c x.2
    have hx := translated_sub_apply (firstOrderExt E p f) p (f p) (p + x.1)
    have hcx := translated_sub_apply (firstOrderExt E p f) p (f p) (p + c • x.1)
    simp only [add_sub_cancel_left] at hx hcx
    simpa only [hx, hcx, Submodule.coe_smul, RingHom.id_apply] using hsmul
  norm_map' x := by
    have hx : p + x.1 ∈ genSpan E p := (mem_genSpanSubmodule_iff hp x.1).mp x.2
    have hdist := isDaIsometryOn_firstOrderExt hp hf (p + x.1) hx p (mem_genSpan_self hp)
    rw [firstOrderExt_self hp hf, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hdist
    exact hdist

/-- Evaluation of `firstOrderExtLinearIsometry`. -/
@[simp]
theorem firstOrderExtLinearIsometry_apply (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    (x : genSpanSubmodule E p hp) :
    firstOrderExtLinearIsometry E p hp f hf x = firstOrderExt E p f (p + x.1) - f p :=
  rfl

/-- Relating `firstOrderExtLinearIsometry` to `T_{-f(p)} ∘ F ∘ T_p`. -/
theorem firstOrderExtLinearIsometry_eq_translated (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    (x : genSpanSubmodule E p hp) :
    firstOrderExtLinearIsometry E p hp f hf x =
      (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) x.1 := by
  have hx := translated_sub_apply (firstOrderExt E p f) p (f p) (p + x.1)
  simp only [add_sub_cancel_left] at hx
  exact hx.symm

/-- Evaluating `firstOrderExtLinearIsometry` on `u - p` for `u ∈ genSpan E p`. -/
theorem firstOrderExtLinearIsometry_apply_sub (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    {u : MaSpace a ha} (hu : u ∈ genSpan E p) :
    firstOrderExtLinearIsometry E p hp f hf ⟨u - p, (mem_genSpan_iff_sub_mem hp u).mp hu⟩ =
      firstOrderExt E p f u - f p := by
  have hsub : p + (u - p) = u := by abel
  rw [firstOrderExtLinearIsometry_apply, hsub]

/-- Evaluating `firstOrderExtLinearIsometry` on `y - p` for `y ∈ E`. -/
theorem firstOrderExtLinearIsometry_apply_of_mem (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    {y : MaSpace a ha} (hy : y ∈ E) :
    firstOrderExtLinearIsometry E p hp f hf
        ⟨y - p, (mem_genSpan_iff_sub_mem hp y).mp (subset_genSpan hp hy)⟩ =
      f y - f p := by
  rw [firstOrderExtLinearIsometry_apply_sub E p hp f hf (subset_genSpan hp hy),
    firstOrderExt_apply_of_mem hp hf hy]

/-- Expressing `firstOrderExt E p f u` via `firstOrderExtLinearIsometry`. -/
theorem firstOrderExt_eq_add_linearIsometry (E : Set (MaSpace a ha)) (p : MaSpace a ha)
    (hp : p ∈ E) (f : MaSpace a ha → MaSpace a ha) (hf : IsDaIsometryOn E f)
    {u : MaSpace a ha} (hu : u ∈ genSpan E p) :
    firstOrderExt E p f u =
      f p + firstOrderExtLinearIsometry E p hp f hf
        ⟨u - p, (mem_genSpan_iff_sub_mem hp u).mp hu⟩ := by
  rw [firstOrderExtLinearIsometry_apply_sub E p hp f hf hu]
  abel

/-- Continuity of `firstOrderExt E p f` on `genSpan E p`. -/
theorem continuousOn_firstOrderExt {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    ContinuousOn (firstOrderExt E p f) (genSpan E p) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
  rw [isDaIsometryOn_firstOrderExt hp hf y hy x hx]
  exact hxy

/-- Bundled theorem combining all first-order extension properties: `firstOrderExt E p f` is a
$d_a$-isometry extending `f` on `E` whose shift `T_{-f(p)} ∘ F ∘ T_p` preserves inner products
and is linear on `genSpanSubmodule E p hp`. -/
theorem firstOrderExt_linear_extension_thm {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E f) :
    IsDaIsometryOn (genSpan E p) (firstOrderExt E p f) ∧
      (∀ u ∈ genSpan E p, ∀ v ∈ genSpan E p,
        ⟪(translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (u - p),
          (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) (v - p)⟫_ℝ =
          ⟪u - p, v - p⟫_ℝ) ∧
      IsLinearMap ℝ
        (fun x : genSpanSubmodule E p hp ↦
          (translation (-f p) ∘ firstOrderExt E p f ∘ translation p) x.1) ∧
      Set.EqOn (firstOrderExt E p f) f E :=
  ⟨isDaIsometryOn_firstOrderExt hp hf,
   fun _ hu _ hv ↦ inner_translated_firstOrderExt_eq hp hf hu hv,
   firstOrderExt_translated_isLinearMap hp hf,
   firstOrderExt_eq_of_mem hp hf⟩

end MainTheorem

end Papers.arxiv_2112_13563
