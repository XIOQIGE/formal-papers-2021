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

public import Papers.arxiv_2112_13563.WholeSpaceExt

/-!
# Finite-Dimensional Euclidean Space Applications

This module formalizes Section 9 of Soon-Mo Jung, *"Extension of isometries in real Hilbert
spaces"* (`arXiv:2112.13563v1`).

For any weight sequence $a : \mathbb{N} \to (0, \infty)$ satisfying $a_i = 1$ for $i < n$ and
$\sum_{i=0}^\infty a_i^2 < \infty$, `WeightedLp.finSupportLinearIsometry` identifies
`EuclideanSpace ℝ (Fin n)` isometrically with the closed coordinate-support subspace
$\{x \in M_a \mid \forall i \ge n,\, x_i = 0\}$, recovering the standard Euclidean inner product and
norm. We construct intrinsic Euclidean-space counterparts of the generalized linear spans, index
sets, extensions $F_2$, extension intervals $\tilde{J}$, and whole-space extensions $G_2$, prove
exact transport identities under the embedding, deduce both the embedded `MaSpace` version and the
intrinsic `EuclideanSpace ℝ (Fin n)` version of the repaired finite-dimensional extension theorem
(adding `IsCoordProdFin (genSpanTwoFin E₁ p)`), and exhibit a concrete two-dimensional joint
non-vacuity witness.

## Main declarations

* `Papers.arxiv_2112_13563.finExtendWeight`, `Papers.arxiv_2112_13563.finExtendWeight_pos`,
  `Papers.arxiv_2112_13563.finExtendWeight_eq_one`,
  `Papers.arxiv_2112_13563.summable_finExtendWeight_sq`: canonical unit-initial-segment
  square-summable weight extension.
* `Papers.arxiv_2112_13563.finEmb`, `Papers.arxiv_2112_13563.finProj`,
  `Papers.arxiv_2112_13563.finProjCLM`,
  `Papers.arxiv_2112_13563.inner_finEmb_eq_sum`,
  `Papers.arxiv_2112_13563.norm_finEmb_eq_sqrt`: isometric identification of
  `EuclideanSpace ℝ (Fin n)` with the initial-$n$-coordinate subspace of `MaSpace a ha`.
* `Papers.arxiv_2112_13563.unitCubeFin`, `Papers.arxiv_2112_13563.IsEucIsometryOn`,
  `Papers.arxiv_2112_13563.IsEucIsometry`, `Papers.arxiv_2112_13563.translationFin`,
  `Papers.arxiv_2112_13563.indexSetFin`, `Papers.arxiv_2112_13563.IsCoordProdFin`,
  `Papers.arxiv_2112_13563.genSpanFin`, `Papers.arxiv_2112_13563.genSpanIterFin`,
  `Papers.arxiv_2112_13563.genSpanTwoFin`,
  `Papers.arxiv_2112_13563.genSpanTwoFinSubmodule`,
  `Papers.arxiv_2112_13563.firstOrderExtFin`, `Papers.arxiv_2112_13563.extIterFin`,
  `Papers.arxiv_2112_13563.extTwoFin`, `Papers.arxiv_2112_13563.tildeIntervalFin`,
  `Papers.arxiv_2112_13563.wholeSpaceExtFin`: intrinsic Euclidean-space counterparts of the
  infinite-dimensional constructions.
* `Papers.arxiv_2112_13563.wholeSpaceExtFin_extension_thm`,
  `Papers.arxiv_2112_13563.wholeSpaceExt_finEmbedded_extension_thm`: repaired finite-dimensional
  isometric extension theorem in both intrinsic `EuclideanSpace ℝ (Fin n)` and embedded
  `MaSpace a ha` forms.
* `Papers.arxiv_2112_13563.witnessSetFin2`,
  `Papers.arxiv_2112_13563.wholeSpaceExtFin_witness_joint_nonvacuity`: concrete
  two-dimensional joint non-vacuity certificate.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Section 9):
  - Section 9 embedding (`lines 3612–3641`): `finExtendWeight`, `finEmb`,
    `inner_finEmb_eq_sum`, `norm_finEmb_eq_sqrt`
  - `thm:9.1` (repaired): `wholeSpaceExtFin_extension_thm`,
    `wholeSpaceExt_finEmbedded_extension_thm`

## Formalization Notes

* Theorem 9.1 (`thm:9.1`) inherits the same omitted coordinate-product hypothesis as Theorem 8.3
  (`thm:3.17`): without `IsCoordProdFin (genSpanTwoFin E₁ p)`, `wholeSpaceExtFin` can fail to
  extend `extTwoFin` (and `f`) for $n \ge 2$ on the bounded diagonal two-point set
  $\{0, e_0 + e_1\} \subseteq [0, 1]^2$ (see `README.md#formalization-notes`). Adding
  `IsCoordProdFin (genSpanTwoFin E₁ p)` makes the theorem hold.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

/-! ### Section 1: Weight extensions and isometric Euclidean embeddings into $M_a$ -/

section EuclideanEmbedding

/-- Canonical weight extending the unit weights on `{0, ..., n - 1}` with `geomHalfWeight` on the
tail `i ≥ n`. -/
def finExtendWeight (n i : ℕ) : ℝ :=
  if i < n then 1 else WeightedLp.geomHalfWeight (i - n)

/-- Strict positivity of `finExtendWeight n`. -/
theorem finExtendWeight_pos (n i : ℕ) : 0 < finExtendWeight n i := by
  dsimp only [finExtendWeight]
  split_ifs
  · exact zero_lt_one
  · exact WeightedLp.geomHalfWeight_pos (i - n)

/-- `finExtendWeight n i = 1` for all `i < n`. -/
theorem finExtendWeight_eq_one (n i : ℕ) (hi : i < n) : finExtendWeight n i = 1 := by
  simp [finExtendWeight, hi]

/-- Square-summability of `finExtendWeight n`. -/
theorem summable_finExtendWeight_sq (n : ℕ) : Summable fun i ↦ finExtendWeight n i ^ 2 := by
  rw [← summable_nat_add_iff n]
  have hterm : (fun i : ℕ ↦ finExtendWeight n (i + n) ^ 2) =
      fun i : ℕ ↦ WeightedLp.geomHalfWeight i ^ 2 := by
    funext i
    have hnot : ¬ (i + n < n) := by omega
    simp [finExtendWeight, hnot]
  rw [hterm]
  exact WeightedLp.summable_geomHalfWeight_sq

/-- Isometric embedding of `EuclideanSpace ℝ (Fin n)` onto the first `n` coordinates of
`MaSpace a ha` when `∀ i < n, a i = 1`. -/
abbrev finEmb (n : ℕ) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] MaSpace a ha :=
  WeightedLp.finSupportLinearIsometry ℝ ha hw1

/-- Evaluation of `finEmb`. -/
theorem finEmb_apply {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1)
    (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    finEmb n ha hw1 x i = if h : i < n then x ⟨i, h⟩ else 0 :=
  WeightedLp.finSupportLinearIsometry_apply ℝ ha hw1 x i

/-- Projection map from `MaSpace a ha` onto the first `n` coordinates in
`EuclideanSpace ℝ (Fin n)`. -/
def finProj (n : ℕ) {a : ℕ → ℝ} {ha : ∀ i, 0 < a i} (z : MaSpace a ha) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ z i.1)

/-- Coordinate evaluation of `finProj`. -/
@[simp]
theorem finProj_apply {n : ℕ} {a : ℕ → ℝ} {ha : ∀ i, 0 < a i} (z : MaSpace a ha) (i : Fin n) :
    finProj n z i = z i.1 :=
  rfl

/-- Continuous linear projection from `MaSpace a ha` onto the first `n` coordinates in
`EuclideanSpace ℝ (Fin n)`. -/
def finProjCLM (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) :
    MaSpace a ha →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := finProj n
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := by
    have hcoord : Continuous (fun z : MaSpace a ha ↦ fun i : Fin n ↦ z i.1) :=
      continuous_pi fun i ↦
        (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) (X := ℝ) i.1).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hcoord

/-- Evaluation of `finProjCLM`. -/
@[simp]
theorem finProjCLM_apply (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (z : MaSpace a ha) :
    finProjCLM n a ha z = finProj n z :=
  rfl

/-- `finProj` is a left inverse of `finEmb`. -/
@[simp]
theorem finProj_finEmb {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1)
    (x : EuclideanSpace ℝ (Fin n)) : finProj n (finEmb n ha hw1 x) = x := by
  ext i
  simp [finProj_apply, i.isLt]

/-- On `WeightedLp.supportSubmodule ℝ {i : ℕ | i < n}`, `finEmb` is a right inverse of `finProj`. -/
theorem finEmb_finProj_of_mem_support {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) {z : MaSpace a ha}
    (hz : z ∈ WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ
      {i : ℕ | i < n}) :
    finEmb n ha hw1 (finProj n z) = z := by
  ext i
  rw [finEmb_apply]
  by_cases hi : i < n
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    exact ((WeightedLp.mem_supportSubmodule_iff _ z).mp hz i hi).symm

/-- `finEmb` maps the `i`-th standard Euclidean basis vector to `basisVec a ha i.1`. -/
@[simp]
theorem finEmb_single {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1)
    (i : Fin n) :
    finEmb n ha hw1 (EuclideanSpace.single i (1 : ℝ)) = basisVec a ha i.1 := by
  ext k
  rw [finEmb_apply, basisVec_apply]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte, PiLp.single_apply]
    by_cases hki : (⟨k, hk⟩ : Fin n) = i
    · have hval : k = i.1 := congrArg Fin.val hki
      simp [hval]
    · have hval : k ≠ i.1 := fun h ↦ hki (Fin.ext h)
      simp [Fin.ext_iff, hval]
  · have hne : k ≠ i.1 := fun h ↦ hk (h ▸ i.isLt)
    simp [hk, hne]

/-- Inner product of embedded Euclidean vectors equals the standard dot product
`∑ i : Fin n, x i * y i`. -/
theorem inner_finEmb_eq_sum {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪finEmb n ha hw1 x, finEmb n ha hw1 y⟫_ℝ = ∑ i : Fin n, x i * y i := by
  rw [(finEmb n ha hw1).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Norm of an embedded Euclidean vector equals `Real.sqrt (∑ i : Fin n, x i ^ 2)`. -/
theorem norm_finEmb_eq_sqrt {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖finEmb n ha hw1 x‖ = Real.sqrt (∑ i : Fin n, x i ^ 2) := by
  rw [(finEmb n ha hw1).norm_map]
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (finEmb n ha hw1).inner_map_map,
      inner_finEmb_eq_sum ha hw1 x x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg x)]

end EuclideanEmbedding

/-! ### Section 2: Intrinsic Euclidean-space generalized spans, index sets, and extensions -/

section EuclideanObjects

/-- Unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCubeFin (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitCubeFin`. -/
@[simp, grind =]
theorem mem_unitCubeFin_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ unitCubeFin n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- An element `x : EuclideanSpace ℝ (Fin n)` lies in `unitCubeFin n` iff `finEmb x ∈ unitCube`. -/
theorem finEmb_mem_unitCube_iff {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (x : EuclideanSpace ℝ (Fin n)) :
    finEmb n ha hw1 x ∈ unitCube a ha ↔ x ∈ unitCubeFin n := by
  simp only [mem_unitCube_iff, mem_unitCubeFin_iff]
  constructor
  · intro hx i
    simpa [finEmb_apply, i.isLt] using hx i.1
  · intro hx k
    by_cases hk : k < n
    · simpa [finEmb_apply, hk] using hx ⟨k, hk⟩
    · simp [hk]

/-- Metric isometry predicate on a subset `E ⊆ EuclideanSpace ℝ (Fin n)`. -/
def IsEucIsometryOn {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y

/-- Unfolding lemma for `IsEucIsometryOn`. -/
@[simp]
theorem isEucIsometryOn_iff {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsEucIsometryOn E f ↔ ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y :=
  Iff.rfl

/-- Metric isometry `f : E₁ → E₂` in `EuclideanSpace ℝ (Fin n)`. -/
def IsEucIsometry {n : ℕ} (E₁ E₂ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Set.MapsTo f E₁ E₂ ∧ IsEucIsometryOn E₁ f

/-- Unfolding lemma for `IsEucIsometry`. -/
@[simp]
theorem isEucIsometry_iff {n : ℕ} (E₁ E₂ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsEucIsometry E₁ E₂ f ↔
      Set.MapsTo f E₁ E₂ ∧ ∀ x ∈ E₁, ∀ y ∈ E₁, dist (f x) (f y) = dist x y :=
  Iff.rfl

/-- Translation $T_c(x) = x + c$ in `EuclideanSpace ℝ (Fin n)`. -/
def translationFin {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + c

/-- Evaluation of `translationFin`. -/
@[simp, grind =]
theorem translationFin_apply {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    translationFin c x = x + c :=
  rfl

/-- Index set $\Lambda(E) \subseteq \mathrm{Fin}\,n$ of a subset `E ⊆ EuclideanSpace ℝ (Fin n)`. -/
def indexSetFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Set (Fin n) :=
  {i | ∃ x ∈ E, ∃ α : ℝ, α ≠ 0 ∧ x + α • EuclideanSpace.single i (1 : ℝ) ∈ E}

/-- Membership characterization for `indexSetFin`. -/
@[simp, grind =]
theorem mem_indexSetFin_iff {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    i ∈ indexSetFin E ↔
      ∃ x ∈ E, ∃ α : ℝ, α ≠ 0 ∧ x + α • EuclideanSpace.single i (1 : ℝ) ∈ E :=
  Iff.rfl

/-- Coordinate-product closure of a subset `E ⊆ EuclideanSpace ℝ (Fin n)`. -/
def IsCoordProdFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ i : Fin n, x + (y i - x i) • EuclideanSpace.single i (1 : ℝ) ∈ E

/-- Unfolding lemma for `IsCoordProdFin`. -/
theorem isCoordProdFin_iff {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsCoordProdFin E ↔
      ∀ x ∈ E, ∀ y ∈ E, ∀ i : Fin n, x + (y i - x i) • EuclideanSpace.single i (1 : ℝ) ∈ E :=
  Iff.rfl

/-- First-order generalized linear span witness predicate in `EuclideanSpace ℝ (Fin n)`. -/
def IsGenSpanRepFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (m : ℕ)
    (xRep : Fin (m + 1) → ℕ → EuclideanSpace ℝ (Fin n)) (α : Fin (m + 1) → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i j, xRep i j ∈ E) ∧
    Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p))
      atTop (nhds v)

/-- First-order generalized linear span $\mathrm{GS}(E, p)$ in `EuclideanSpace ℝ (Fin n)`. -/
def genSpanFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∃ m xRep α, IsGenSpanRepFin E p m xRep α (u - p)}

/-- Membership characterization for `genSpanFin`. -/
@[simp]
theorem mem_genSpanFin_iff {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p u : EuclideanSpace ℝ (Fin n)) :
    u ∈ genSpanFin E p ↔ ∃ m xRep α, IsGenSpanRepFin E p m xRep α (u - p) :=
  Iff.rfl

/-- Iterated generalized linear spans $\mathrm{GS}^k(E, p)$ in `EuclideanSpace ℝ (Fin n)`. -/
def genSpanIterFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℕ → Set (EuclideanSpace ℝ (Fin n))
  | 0 => E
  | 1 => genSpanFin E p
  | k + 2 => genSpanFin (genSpanIterFin E p r (k + 1) ∩ Metric.ball p r) p

/-- Zero-th step of `genSpanIterFin`. -/
@[simp]
theorem genSpanIterFin_zero {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) : genSpanIterFin E p r 0 = E :=
  rfl

/-- First step of `genSpanIterFin`. -/
@[simp]
theorem genSpanIterFin_one {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) : genSpanIterFin E p r 1 = genSpanFin E p :=
  rfl

/-- Inductive step of `genSpanIterFin`. -/
@[simp]
theorem genSpanIterFin_add_two {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) (k : ℕ) :
    genSpanIterFin E p r (k + 2) =
      genSpanFin (genSpanIterFin E p r (k + 1) ∩ Metric.ball p r) p :=
  rfl

/-- Canonical second-order generalized linear span $\mathrm{GS}^2(E, p)$ in
`EuclideanSpace ℝ (Fin n)`. -/
def genSpanTwoFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  genSpanIterFin E p 1 2

/-- Unfolding lemma for `genSpanTwoFin`. -/
theorem genSpanTwoFin_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) : genSpanTwoFin E p = genSpanIterFin E p 1 2 :=
  rfl

/-- First-order extension $F : \mathrm{GS}(E, p) \to \mathbb{R}^n$ via the canonical finite
embedding. -/
def firstOrderExtFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let emb₀ := finEmb n (finExtendWeight_pos n) (finExtendWeight_eq_one n)
  finProj n (firstOrderExt (emb₀ '' E) (emb₀ p) (emb₀ ∘ f ∘ finProj n) (emb₀ u))

/-- Iterated $k$th-order extension $F_k : \mathrm{GS}^k(E, p) \to \mathbb{R}^n$. -/
def extIterFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let emb₀ := finEmb n (finExtendWeight_pos n) (finExtendWeight_eq_one n)
  finProj n (extIter (emb₀ '' E) (emb₀ p) r (emb₀ ∘ f ∘ finProj n) k (emb₀ u))

/-- Second-order extension $F_2 : \mathrm{GS}^2(E, p) \to \mathbb{R}^n$. -/
def extTwoFin {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  extIterFin E p 1 f 2 u

/-- Unfolding lemma for `extTwoFin`. -/
theorem extTwoFin_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : extTwoFin E p f u = extIterFin E p 1 f 2 u :=
  rfl

/-- Finite-dimensional extension interval $\tilde{J} \subseteq [0, 1]^n$ with `[0, 1]` on
coordinates `i ∈ Λ` and `{p i}` on `i ∉ Λ`. -/
def tildeIntervalFin {n : ℕ} (Λ : Finset (Fin n)) (p : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, i ∉ Λ → x i = p i) ∧ (∀ i ∈ Λ, x i ∈ Set.Icc (0 : ℝ) 1)}

/-- Membership characterization for `tildeIntervalFin`. -/
@[simp, grind =]
theorem mem_tildeIntervalFin_iff {n : ℕ} (Λ : Finset (Fin n))
    (p x : EuclideanSpace ℝ (Fin n)) :
    x ∈ tildeIntervalFin Λ p ↔
      (∀ i, i ∉ Λ → x i = p i) ∧ (∀ i ∈ Λ, x i ∈ Set.Icc (0 : ℝ) 1) :=
  Iff.rfl

/-- The base point `p` belongs to `tildeIntervalFin Λ p` when `p ∈ unitCubeFin n`. -/
theorem mem_tildeIntervalFin_self {n : ℕ} (Λ : Finset (Fin n))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ unitCubeFin n) : p ∈ tildeIntervalFin Λ p :=
  ⟨fun _ _ ↦ rfl, fun i _ ↦ (mem_unitCubeFin_iff n p).mp hp i⟩

/-- The finite-dimensional orthogonal series extension
$G_2(u) = q + \sum_{i \in \Lambda} \langle u - p, e_i \rangle e'_i$ in
`EuclideanSpace ℝ (Fin n)`. -/
def wholeSpaceExtFin {n : ℕ} (Λ : Finset (Fin n)) (p q : EuclideanSpace ℝ (Fin n))
    (e' : Fin n → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  q + ∑ i ∈ Λ, ⟪u - p, EuclideanSpace.single i (1 : ℝ)⟫_ℝ • e' i

/-- Unfolding lemma for `wholeSpaceExtFin`. -/
theorem wholeSpaceExtFin_def {n : ℕ} (Λ : Finset (Fin n)) (p q : EuclideanSpace ℝ (Fin n))
    (e' : Fin n → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    wholeSpaceExtFin Λ p q e' u =
      q + ∑ i ∈ Λ, ⟪u - p, EuclideanSpace.single i (1 : ℝ)⟫_ℝ • e' i :=
  rfl

end EuclideanObjects

/-! ### Section 3: Exact transport identities between `EuclideanSpace ℝ (Fin n)` and `MaSpace` -/

section TransportIdentities

/-- Transport of `IsEucIsometryOn` along `finEmb` to `IsDaIsometryOn`. -/
theorem isDaIsometryOn_finEmb_iff {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDaIsometryOn (finEmb n ha hw1 '' E) (finEmb n ha hw1 ∘ f ∘ finProj n) ↔
      IsEucIsometryOn E f := by
  constructor
  · intro hf x hx y hy
    have hdist := hf (finEmb n ha hw1 x) ⟨x, hx, rfl⟩ (finEmb n ha hw1 y) ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, finProj_finEmb, (finEmb n ha hw1).isometry.dist_eq] using
      hdist
  · rintro hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, finProj_finEmb, (finEmb n ha hw1).isometry.dist_eq]
    exact hf x hx y hy

/-- Transport of `indexSetFin` under `finEmb`: `indexSet (finEmb '' S) = Fin.val '' indexSetFin S`.
-/
theorem indexSet_finEmb_image {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (S : Set (EuclideanSpace ℝ (Fin n))) :
    indexSet (finEmb n ha hw1 '' S) = Fin.val '' indexSetFin S := by
  ext k
  rw [mem_indexSet_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, α, hα, ⟨y, hy, hy_eq⟩⟩
    have hkn : k < n := by
      by_contra hnot
      have hcoord := congrArg (fun z : MaSpace a ha ↦ z k) hy_eq
      simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
        smul_eq_mul, mul_one, finEmb_apply, hnot, ↓reduceDIte, zero_add] at hcoord
      exact hα hcoord.symm
    refine ⟨⟨k, hkn⟩, ⟨x, hx, α, hα, ?_⟩, rfl⟩
    have heq : finEmb n ha hw1 (x + α • EuclideanSpace.single ⟨k, hkn⟩ (1 : ℝ)) =
        finEmb n ha hw1 y := by
      rw [map_add, map_smul, finEmb_single]
      exact hy_eq.symm
    have hxy := (finEmb n ha hw1).injective heq
    rwa [hxy]
  · rintro ⟨i, ⟨x, hx, α, hα, hx'⟩, rfl⟩
    refine ⟨finEmb n ha hw1 x, ⟨x, hx, rfl⟩, α, hα,
      ⟨x + α • EuclideanSpace.single i (1 : ℝ), hx', ?_⟩⟩
    rw [map_add, map_smul, finEmb_single]

/-- Characterization of `IsCoordProdFin` via `IsCoordProd` of the `finEmb` image. -/
theorem isCoordProdFin_iff_isCoordProd {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsCoordProdFin S ↔ IsCoordProd (finEmb n ha hw1 '' S) := by
  constructor
  · rintro hS _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k
    by_cases hk : k < n
    · refine ⟨x + (y ⟨k, hk⟩ - x ⟨k, hk⟩) • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ),
        hS x hx y hy ⟨k, hk⟩, ?_⟩
      rw [map_add, map_smul, finEmb_single, finEmb_apply, finEmb_apply]
      simp only [hk, ↓reduceDIte]
    · refine ⟨x, hx, ?_⟩
      simp [hk]
  · intro hS x hx y hy i
    have hmem := hS (finEmb n ha hw1 x) ⟨x, hx, rfl⟩ (finEmb n ha hw1 y) ⟨y, hy, rfl⟩ i.1
    obtain ⟨z, hz, hz_eq⟩ := hmem
    have heq : finEmb n ha hw1 z =
        finEmb n ha hw1 (x + (y i - x i) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [map_add, map_smul, finEmb_single]
      simpa [finEmb_apply, i.isLt] using hz_eq
    rwa [← (finEmb n ha hw1).injective heq]

/-- Transport of `genSpanFin`: `finEmb '' genSpanFin E p = genSpan (finEmb '' E) (finEmb p)`. -/
theorem finEmb_image_genSpanFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    finEmb n ha hw1 '' genSpanFin E p = genSpan (finEmb n ha hw1 '' E) (finEmb n ha hw1 p) := by
  let emb := finEmb n ha hw1
  ext w
  constructor
  · rintro ⟨u, ⟨m, xRep, α, hxRep, hlim⟩, rfl⟩
    refine ⟨m, fun i j ↦ emb (xRep i j), α, fun i j ↦ ⟨xRep i j, hxRep i j, rfl⟩, ?_⟩
    have hterm : (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (emb (xRep i j) - emb p)) =
        fun N : ℕ ↦ emb (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p)) := by
      funext N
      simp only [map_sum, map_smul, map_sub]
    rw [hterm, ← emb.map_sub]
    exact (emb.continuous.tendsto _).comp hlim
  · rintro ⟨m, yRep, α, hyRep, hlim⟩
    choose xRep hxRep_mem hxRep_eq using fun i j ↦ hyRep i j
    let supSub := WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ
      {i : ℕ | i < n}
    have hclosed : IsClosed (supSub : Set (MaSpace a ha)) :=
      WeightedLp.isClosed_supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) {i : ℕ | i < n}
    have hseq_mem : ∀ N : ℕ,
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (yRep i j - emb p)) ∈ supSub := by
      intro N
      refine supSub.sum_mem fun i _ ↦ supSub.sum_mem fun j _ ↦ supSub.smul_mem _ ?_
      dsimp only [supSub]
      rw [← hxRep_eq i j, ← emb.map_sub, ← WeightedLp.range_finSupportLinearIsometry ℝ ha hw1]
      exact ⟨xRep i j - p, rfl⟩
    have hw_sub : w - emb p ∈ supSub := hclosed.mem_of_tendsto hlim (Eventually.of_forall hseq_mem)
    have hlim_fin : Tendsto (fun N : ℕ ↦
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p))
        atTop (nhds (finProj n (w - emb p))) := by
      have hmap := ((finProjCLM n a ha).continuous.tendsto _).comp hlim
      have hterm : (fun N : ℕ ↦ finProjCLM n a ha
            (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (yRep i j - emb p))) =
          fun N ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p) := by
        funext N
        simp only [map_sum, map_smul, map_sub, finProjCLM_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hxRep_eq i j]
        simp [emb, finProj_finEmb]
      dsimp only [Function.comp_def] at hmap
      rw [hterm] at hmap
      simpa [finProjCLM_apply] using hmap
    let u : EuclideanSpace ℝ (Fin n) := p + finProj n (w - emb p)
    refine ⟨u, ⟨m, xRep, α, hxRep_mem, ?_⟩, ?_⟩
    · simpa [u, add_sub_cancel_left] using hlim_fin
    · dsimp only [u]
      rw [map_add, finEmb_finProj_of_mem_support ha hw1 hw_sub]
      abel

/-- Transport of `genSpanIterFin` under `finEmb`. -/
theorem finEmb_image_genSpanIterFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) (k : ℕ) :
    finEmb n ha hw1 '' genSpanIterFin E p r k =
      genSpanIter (finEmb n ha hw1 '' E) (finEmb n ha hw1 p) r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact finEmb_image_genSpanFin ha hw1 E p
    | succ m =>
      have hinter : finEmb n ha hw1 '' (genSpanIterFin E p r (m + 1) ∩ Metric.ball p r) =
          genSpanIter (finEmb n ha hw1 '' E) (finEmb n ha hw1 p) r (m + 1) ∩
            Metric.ball (finEmb n ha hw1 p) r := by
        ext z
        constructor
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
          refine ⟨ih ▸ ⟨x, hx₁, rfl⟩, ?_⟩
          simpa only [Metric.mem_ball, (finEmb n ha hw1).isometry.dist_eq] using hx₂
        · rintro ⟨hz₁, hz₂⟩
          rw [← ih] at hz₁
          obtain ⟨x, hx, rfl⟩ := hz₁
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          simpa only [Metric.mem_ball, (finEmb n ha hw1).isometry.dist_eq] using hz₂
      rw [genSpanIterFin_add_two, genSpanIter_add_two, finEmb_image_genSpanFin ha hw1, hinter]

/-- Transport of `genSpanTwoFin`:
`finEmb '' genSpanTwoFin E p = genSpanTwo (finEmb '' E) (finEmb p)`. -/
theorem finEmb_image_genSpanTwoFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    finEmb n ha hw1 '' genSpanTwoFin E p =
      genSpanTwo (finEmb n ha hw1 '' E) (finEmb n ha hw1 p) := by
  rw [genSpanTwoFin_def, genSpanTwo_def]
  exact finEmb_image_genSpanIterFin ha hw1 E p 1 2

/-- Zero-shifted second-order generalized linear span `genSpanTwoFin E p - p` as a real `Submodule`
of `EuclideanSpace ℝ (Fin n)`. -/
def genSpanTwoFinSubmodule {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ E) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (genSpanTwoSubmodule (finEmb n (finExtendWeight_pos n) (finExtendWeight_eq_one n) '' E)
      (finEmb n (finExtendWeight_pos n) (finExtendWeight_eq_one n) p)
      (Set.mem_image_of_mem _ hp)).comap
    (finEmb n (finExtendWeight_pos n) (finExtendWeight_eq_one n)).toLinearMap

/-- Membership characterization for `genSpanTwoFinSubmodule`. -/
@[simp]
theorem mem_genSpanTwoFinSubmodule_iff {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ E) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ genSpanTwoFinSubmodule E p hp ↔ p + v ∈ genSpanTwoFin E p := by
  dsimp only [genSpanTwoFinSubmodule]
  rw [Submodule.mem_comap, LinearIsometry.coe_toLinearMap, mem_genSpanTwoSubmodule_iff,
    ← map_add,
    ← finEmb_image_genSpanTwoFin (finExtendWeight_pos n) (finExtendWeight_eq_one n) E p]
  exact (finEmb n (finExtendWeight_pos n) (finExtendWeight_eq_one n)).injective.mem_set_image

private lemma firstOrderExt_finEmb_mem_support {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) {E : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E f)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ genSpanFin E p) :
    firstOrderExt (finEmb n ha hw1 '' E) (finEmb n ha hw1 p)
        (finEmb n ha hw1 ∘ f ∘ finProj n) (finEmb n ha hw1 u) ∈
      WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ {i : ℕ | i < n} := by
  let emb := finEmb n ha hw1
  let fa : MaSpace a ha → MaSpace a ha := emb ∘ f ∘ finProj n
  obtain ⟨m, xRep, α, hxRep, hlim⟩ := (mem_genSpanFin_iff E p u).mp hu
  have hrep : IsGenSpanRep (emb '' E) (emb p) m (fun i j ↦ emb (xRep i j)) α
      (emb u - emb p) := by
    refine ⟨fun i j ↦ ⟨xRep i j, hxRep i j, rfl⟩, ?_⟩
    have hterm : (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (emb (xRep i j) - emb p)) =
        fun N : ℕ ↦ emb (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p)) := by
      funext N; simp only [map_sum, map_smul, map_sub]
    rw [hterm, ← emb.map_sub]
    exact (emb.continuous.tendsto _).comp hlim
  have hfa : IsDaIsometryOn (emb '' E) fa := (isDaIsometryOn_finEmb_iff ha hw1 E f).mpr hf
  have hlim_img := tendsto_firstOrderExt_sub_of_isGenSpanRep (⟨p, hp, rfl⟩ : emb p ∈ emb '' E) hfa
    hrep
  let supSub := WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ
    {i : ℕ | i < n}
  have hclosed : IsClosed (supSub : Set (MaSpace a ha)) :=
    WeightedLp.isClosed_supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) {i : ℕ | i < n}
  have hseq : ∀ N : ℕ,
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-fa (emb p)) ∘ fa ∘ translation (emb p))
          (emb (xRep i j) - emb p)) ∈ supSub := by
    intro N
    refine supSub.sum_mem fun i _ ↦ supSub.sum_mem fun j _ ↦ supSub.smul_mem _ ?_
    simp only [Function.comp_apply, translation_apply, sub_add_cancel, fa, emb, finProj_finEmb]
    dsimp only [supSub]
    rw [← sub_eq_add_neg, ← (finEmb n ha hw1).map_sub,
      ← WeightedLp.range_finSupportLinearIsometry ℝ ha hw1]
    exact ⟨f (xRep i j) - f p, rfl⟩
  have hsub := hclosed.mem_of_tendsto hlim_img (Eventually.of_forall hseq)
  have hfp : fa (emb p) ∈ supSub := by
    dsimp only [supSub]
    rw [← WeightedLp.range_finSupportLinearIsometry ℝ ha hw1]
    exact ⟨f p, by simp [fa, emb]⟩
  simpa only [sub_add_cancel] using supSub.add_mem hsub hfp

private lemma extIter_finEmb_mem_support {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) {E : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E f)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ u ∈ genSpanIterFin E p r k,
      extIter (finEmb n ha hw1 '' E) (finEmb n ha hw1 p) r
          (finEmb n ha hw1 ∘ f ∘ finProj n) k (finEmb n ha hw1 u) ∈
        WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ {i : ℕ | i < n} := by
  let emb := finEmb n ha hw1
  let fa : MaSpace a ha → MaSpace a ha := emb ∘ f ∘ finProj n
  induction k with
  | zero =>
    intro u _
    rw [extIter_zero, ← WeightedLp.range_finSupportLinearIsometry ℝ ha hw1]
    exact ⟨f u, by simp⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro u hu
      simpa only [zero_add, extIter_one] using firstOrderExt_finEmb_mem_support ha hw1 hp hf hu
    | succ m =>
      intro u hu
      let E₁' := genSpanIterFin E p r (m + 1) ∩ Metric.ball p r
      have hp₁' : p ∈ E₁' := by
        have hp_emb : emb p ∈ genSpanIter (emb '' E) (emb p) r (m + 1) :=
          mem_genSpanIter_self (⟨p, hp, rfl⟩ : emb p ∈ emb '' E) hr (m + 1)
        rw [← finEmb_image_genSpanIterFin ha hw1] at hp_emb
        obtain ⟨x, hx, hxq⟩ := hp_emb
        exact ⟨emb.injective hxq ▸ hx, Metric.mem_ball_self hr⟩
      let gFin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun x ↦ finProj n (extIter (emb '' E) (emb p) r fa (m + 1) (emb x))
      have hgFin_eq : ∀ z ∈ E₁', emb (gFin z) = extIter (emb '' E) (emb p) r fa (m + 1) (emb z) :=
        fun z hz ↦ finEmb_finProj_of_mem_support ha hw1 (ih z hz.1)
      have hfa : IsDaIsometryOn (emb '' E) fa := (isDaIsometryOn_finEmb_iff ha hw1 E f).mpr hf
      have hgFin_iso : IsEucIsometryOn E₁' gFin := by
        intro x hx y hy
        have hx' : emb x ∈ genSpanIter (emb '' E) (emb p) r (m + 1) :=
          finEmb_image_genSpanIterFin ha hw1 E p r (m + 1) ▸ ⟨x, hx.1, rfl⟩
        have hy' : emb y ∈ genSpanIter (emb '' E) (emb p) r (m + 1) :=
          finEmb_image_genSpanIterFin ha hw1 E p r (m + 1) ▸ ⟨y, hy.1, rfl⟩
        have hdist := isDaIsometryOn_extIter (⟨p, hp, rfl⟩ : emb p ∈ emb '' E) hfa hr (m + 1)
          (emb x) hx' (emb y) hy'
        rw [← emb.isometry.dist_eq (gFin x) (gFin y), ← emb.isometry.dist_eq x y, hgFin_eq x hx,
          hgFin_eq y hy]
        exact hdist
      have hmem := firstOrderExt_finEmb_mem_support ha hw1 hp₁' hgFin_iso
        (by simpa [E₁', genSpanIterFin_add_two] using hu)
      have hinter : emb '' E₁' =
          genSpanIter (emb '' E) (emb p) r (m + 1) ∩ Metric.ball (emb p) r := by
        ext z
        constructor
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
          refine ⟨finEmb_image_genSpanIterFin ha hw1 E p r (m + 1) ▸ ⟨x, hx₁, rfl⟩, ?_⟩
          simpa only [Metric.mem_ball, emb.isometry.dist_eq] using hx₂
        · rintro ⟨hz₁, hz₂⟩
          rw [← finEmb_image_genSpanIterFin ha hw1] at hz₁
          obtain ⟨x, hx, rfl⟩ := hz₁
          exact ⟨x, ⟨hx, by rw [Metric.mem_ball, ← emb.isometry.dist_eq]; exact hz₂⟩, rfl⟩
      have heq_on : Set.EqOn (emb ∘ gFin ∘ finProj n) (extIter (emb '' E) (emb p) r fa (m + 1))
          (emb '' E₁') := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [Function.comp_apply, emb, finProj_finEmb]
        exact hgFin_eq x hx
      have hS_iso := (isDaIsometryOn_finEmb_iff ha hw1 E₁' gFin).mpr hgFin_iso
      have hgen_S : emb u ∈ genSpan (emb '' E₁') (emb p) :=
        finEmb_image_genSpanFin ha hw1 E₁' p ▸
          ⟨u, by simpa [E₁', genSpanIterFin_add_two] using hu, rfl⟩
      obtain ⟨m₀, wRep, α₀, hrep₀⟩ := (mem_genSpan_iff _ _ _).mp hgen_S
      have hlim₀ := tendsto_firstOrderExt_sub_of_isGenSpanRep (⟨p, hp₁', rfl⟩ : emb p ∈ emb '' E₁')
        hS_iso hrep₀
      have hterm : (fun N : ℕ ↦ ∑ i : Fin (m₀ + 1), ∑ j ∈ Finset.range N,
            α₀ i j • (translation (-(extIter (emb '' E) (emb p) r fa (m + 1) (emb p))) ∘
              extIter (emb '' E) (emb p) r fa (m + 1) ∘ translation (emb p))
                (wRep i j - emb p)) =
          fun N : ℕ ↦ ∑ i : Fin (m₀ + 1), ∑ j ∈ Finset.range N,
            α₀ i j • (translation (-((emb ∘ gFin ∘ finProj n) (emb p))) ∘
              (emb ∘ gFin ∘ finProj n) ∘ translation (emb p)) (wRep i j - emb p) := by
        funext N
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Function.comp_apply, translation_apply, sub_add_cancel]
        have h1 : (emb ∘ gFin ∘ finProj n) (wRep i j) =
            extIter (emb '' E) (emb p) r fa (m + 1) (wRep i j) := heq_on (hrep₀.1 i j)
        have h2 : (emb ∘ gFin ∘ finProj n) (emb p) =
            extIter (emb '' E) (emb p) r fa (m + 1) (emb p) :=
          heq_on (⟨p, hp₁', rfl⟩ : emb p ∈ emb '' E₁')
        simp only [Function.comp_apply] at h1 h2
        rw [h1, h2]
      have hpS' : emb p ∈ genSpanIter (emb '' E) (emb p) r (m + 1) ∩ Metric.ball (emb p) r := by
        rw [← hinter]; exact ⟨p, hp₁', rfl⟩
      have hS'_iso :
          IsDaIsometryOn (genSpanIter (emb '' E) (emb p) r (m + 1) ∩ Metric.ball (emb p) r)
            (extIter (emb '' E) (emb p) r fa (m + 1)) := fun x hx y hy ↦
        isDaIsometryOn_extIter (⟨p, hp, rfl⟩ : emb p ∈ emb '' E) hfa hr (m + 1) x hx.1 y hy.1
      rw [hinter] at hrep₀
      have hEq_ext := firstOrderExt_eq_of_tendsto hpS' hS'_iso hrep₀ (hterm ▸ hlim₀)
      rw [extIter_add_two]
      have hcancel : extIter (emb '' E) (emb p) r fa (m + 1) (emb p) +
          (firstOrderExt (emb '' E₁') (emb p) (emb ∘ gFin ∘ finProj n) (emb u) -
            (emb ∘ gFin ∘ finProj n) (emb p)) =
          firstOrderExt (emb '' E₁') (emb p) (emb ∘ gFin ∘ finProj n) (emb u) := by
        rw [heq_on (⟨p, hp₁', rfl⟩ : emb p ∈ emb '' E₁')]; abel
      rw [hcancel] at hEq_ext
      rw [hEq_ext]
      exact hmem

private lemma firstOrderExt_congr_eqOn {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}
    {S : Set (MaSpace a ha)} {q : MaSpace a ha} (hq : q ∈ S)
    {g₁ g₂ : MaSpace a ha → MaSpace a ha} (hg₁ : IsDaIsometryOn S g₁)
    (heq : Set.EqOn g₁ g₂ S) {u : MaSpace a ha} (hu : u ∈ genSpan S q) :
    firstOrderExt S q g₁ u = firstOrderExt S q g₂ u := by
  have hg₂ : IsDaIsometryOn S g₂ := fun x hx y hy ↦ by
    rw [← heq hx, ← heq hy]; exact hg₁ x hx y hy
  obtain ⟨m, xRep, α, hrep⟩ := (mem_genSpan_iff _ _ _).mp hu
  have hlim₁ := tendsto_firstOrderExt_sub_of_isGenSpanRep hq hg₁ hrep
  have hterm : (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-g₂ q) ∘ g₂ ∘ translation q) (xRep i j - q)) =
      fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-g₁ q) ∘ g₁ ∘ translation q) (xRep i j - q) := by
    funext N
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, translation_apply, sub_add_cancel, heq (hrep.1 i j), heq hq]
  rw [firstOrderExt_eq_of_tendsto hq hg₂ hrep (hterm ▸ hlim₁), heq hq]
  abel

private lemma firstOrderExt_finEmb_eq_aux {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1a : ∀ i < n, a i = 1) (hb : ∀ i, 0 < b i) (hw1b : ∀ i < n, b i = 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E f)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ genSpanFin E p) :
    finEmb n ha hw1a (finProj n (firstOrderExt (finEmb n hb hw1b '' E) (finEmb n hb hw1b p)
        (finEmb n hb hw1b ∘ f ∘ finProj n) (finEmb n hb hw1b u))) =
      firstOrderExt (finEmb n ha hw1a '' E) (finEmb n ha hw1a p)
        (finEmb n ha hw1a ∘ f ∘ finProj n) (finEmb n ha hw1a u) := by
  let emba := finEmb n ha hw1a
  let embb := finEmb n hb hw1b
  let fa : MaSpace a ha → MaSpace a ha := emba ∘ f ∘ finProj n
  let fb : MaSpace b hb → MaSpace b hb := embb ∘ f ∘ finProj n
  obtain ⟨m, xRep, α, hxRep, hlim⟩ := (mem_genSpanFin_iff E p u).mp hu
  have hrep_a : IsGenSpanRep (emba '' E) (emba p) m (fun i j ↦ emba (xRep i j)) α
      (emba u - emba p) := by
    refine ⟨fun i j ↦ ⟨xRep i j, hxRep i j, rfl⟩, ?_⟩
    have hterm : (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (emba (xRep i j) - emba p)) =
        fun N : ℕ ↦ emba (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p)) := by
      funext N; simp only [map_sum, map_smul, map_sub]
    rw [hterm, ← emba.map_sub]
    exact (emba.continuous.tendsto _).comp hlim
  have hrep_b : IsGenSpanRep (embb '' E) (embb p) m (fun i j ↦ embb (xRep i j)) α
      (embb u - embb p) := by
    refine ⟨fun i j ↦ ⟨xRep i j, hxRep i j, rfl⟩, ?_⟩
    have hterm : (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (embb (xRep i j) - embb p)) =
        fun N : ℕ ↦ embb (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p)) := by
      funext N; simp only [map_sum, map_smul, map_sub]
    rw [hterm, ← embb.map_sub]
    exact (embb.continuous.tendsto _).comp hlim
  have hfa : IsDaIsometryOn (emba '' E) fa := (isDaIsometryOn_finEmb_iff ha hw1a E f).mpr hf
  have hfb : IsDaIsometryOn (embb '' E) fb := (isDaIsometryOn_finEmb_iff hb hw1b E f).mpr hf
  have hlim_b := tendsto_firstOrderExt_sub_of_isGenSpanRep (⟨p, hp, rfl⟩ : embb p ∈ embb '' E) hfb
    hrep_b
  let φ : MaSpace b hb →L[ℝ] MaSpace a ha := emba.toContinuousLinearMap.comp (finProjCLM n b hb)
  have hlim_a : Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
        α i j • (translation (-fa (emba p)) ∘ fa ∘ translation (emba p))
          (emba (xRep i j) - emba p))
      atTop (nhds (φ (firstOrderExt (embb '' E) (embb p) fb (embb u) - fb (embb p)))) := by
    have hmap := (φ.continuous.tendsto _).comp hlim_b
    have hterm : (⇑φ ∘ fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (translation (-fb (embb p)) ∘ fb ∘ translation (embb p))
            (embb (xRep i j) - embb p)) =
        fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N,
          α i j • (translation (-fa (emba p)) ∘ fa ∘ translation (emba p))
            (emba (xRep i j) - emba p) := by
      funext N
      dsimp only [Function.comp_def]
      simp only [map_sum, map_smul, φ, ContinuousLinearMap.comp_apply, finProjCLM_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, translation_apply, sub_add_cancel, fa, fb, emba, embb,
        finProj_finEmb, ← sub_eq_add_neg]
      rw [← (finEmb n hb hw1b).map_sub, finProj_finEmb, LinearIsometry.coe_toContinuousLinearMap,
        (finEmb n ha hw1a).map_sub]
    rw [hterm] at hmap
    exact hmap
  rw [firstOrderExt_eq_of_tendsto (⟨p, hp, rfl⟩ : emba p ∈ emba '' E) hfa hrep_a hlim_a]
  simp only [φ, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    finProjCLM_apply, map_sub, Function.comp_apply, fa, fb, emba, embb, finProj_finEmb]
  abel

private lemma extIter_finEmb_eq_aux {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1a : ∀ i < n, a i = 1) (hb : ∀ i, 0 < b i) (hw1b : ∀ i < n, b i = 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E f)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ u ∈ genSpanIterFin E p r k,
      finEmb n ha hw1a (finProj n (extIter (finEmb n hb hw1b '' E) (finEmb n hb hw1b p) r
          (finEmb n hb hw1b ∘ f ∘ finProj n) k (finEmb n hb hw1b u))) =
        extIter (finEmb n ha hw1a '' E) (finEmb n ha hw1a p) r
          (finEmb n ha hw1a ∘ f ∘ finProj n) k (finEmb n ha hw1a u) := by
  induction k with
  | zero =>
    intro u _
    simp [extIter_zero]
  | succ k ih =>
    cases k with
    | zero =>
      intro u hu
      simpa only [zero_add, extIter_one] using
        firstOrderExt_finEmb_eq_aux ha hw1a hb hw1b hp hf hu
    | succ m =>
      intro u hu
      let emba := finEmb n ha hw1a
      let embb := finEmb n hb hw1b
      let fa : MaSpace a ha → MaSpace a ha := emba ∘ f ∘ finProj n
      let fb : MaSpace b hb → MaSpace b hb := embb ∘ f ∘ finProj n
      let E₁' := genSpanIterFin E p r (m + 1) ∩ Metric.ball p r
      have hp₁' : p ∈ E₁' := by
        have hp_emb : emba p ∈ genSpanIter (emba '' E) (emba p) r (m + 1) :=
          mem_genSpanIter_self (⟨p, hp, rfl⟩ : emba p ∈ emba '' E) hr (m + 1)
        rw [← finEmb_image_genSpanIterFin ha hw1a] at hp_emb
        obtain ⟨x, hx, hxq⟩ := hp_emb
        exact ⟨emba.injective hxq ▸ hx, Metric.mem_ball_self hr⟩
      let gFin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun x ↦ finProj n (extIter (embb '' E) (embb p) r fb (m + 1) (embb x))
      have hfb_iso := (isDaIsometryOn_finEmb_iff hb hw1b E f).mpr hf
      have hfa_iso := (isDaIsometryOn_finEmb_iff ha hw1a E f).mpr hf
      have hgFin_eq_b : ∀ z ∈ E₁',
          embb (gFin z) = extIter (embb '' E) (embb p) r fb (m + 1) (embb z) := fun z hz ↦
        finEmb_finProj_of_mem_support hb hw1b
          (extIter_finEmb_mem_support hb hw1b hp hf hr (m + 1) z hz.1)
      have hgFin_eq_a : ∀ z ∈ E₁',
          emba (gFin z) = extIter (emba '' E) (emba p) r fa (m + 1) (emba z) := fun z hz ↦
        ih z hz.1
      have hgFin_iso : IsEucIsometryOn E₁' gFin := by
        intro x hx y hy
        have hx' : emba x ∈ genSpanIter (emba '' E) (emba p) r (m + 1) :=
          finEmb_image_genSpanIterFin ha hw1a E p r (m + 1) ▸ ⟨x, hx.1, rfl⟩
        have hy' : emba y ∈ genSpanIter (emba '' E) (emba p) r (m + 1) :=
          finEmb_image_genSpanIterFin ha hw1a E p r (m + 1) ▸ ⟨y, hy.1, rfl⟩
        have hdist := isDaIsometryOn_extIter (⟨p, hp, rfl⟩ : emba p ∈ emba '' E) hfa_iso hr (m + 1)
          (emba x) hx' (emba y) hy'
        rw [← emba.isometry.dist_eq (gFin x) (gFin y), ← emba.isometry.dist_eq x y, hgFin_eq_a x hx,
          hgFin_eq_a y hy]
        exact hdist
      have hstep := firstOrderExt_finEmb_eq_aux ha hw1a hb hw1b hp₁' hgFin_iso
        (by simpa [E₁', genSpanIterFin_add_two] using hu)
      have hinter_a : emba '' E₁' =
          genSpanIter (emba '' E) (emba p) r (m + 1) ∩ Metric.ball (emba p) r := by
        ext z
        constructor
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
          refine ⟨finEmb_image_genSpanIterFin ha hw1a E p r (m + 1) ▸ ⟨x, hx₁, rfl⟩, ?_⟩
          simpa only [Metric.mem_ball, emba.isometry.dist_eq] using hx₂
        · rintro ⟨hz₁, hz₂⟩
          rw [← finEmb_image_genSpanIterFin ha hw1a] at hz₁
          obtain ⟨x, hx, rfl⟩ := hz₁
          exact ⟨x, ⟨hx, by rw [Metric.mem_ball, ← emba.isometry.dist_eq]; exact hz₂⟩, rfl⟩
      have hinter_b : embb '' E₁' =
          genSpanIter (embb '' E) (embb p) r (m + 1) ∩ Metric.ball (embb p) r := by
        ext z
        constructor
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
          refine ⟨finEmb_image_genSpanIterFin hb hw1b E p r (m + 1) ▸ ⟨x, hx₁, rfl⟩, ?_⟩
          simpa only [Metric.mem_ball, embb.isometry.dist_eq] using hx₂
        · rintro ⟨hz₁, hz₂⟩
          rw [← finEmb_image_genSpanIterFin hb hw1b] at hz₁
          obtain ⟨x, hx, rfl⟩ := hz₁
          exact ⟨x, ⟨hx, by rw [Metric.mem_ball, ← embb.isometry.dist_eq]; exact hz₂⟩, rfl⟩
      have heq_a : Set.EqOn (emba ∘ gFin ∘ finProj n)
          (extIter (emba '' E) (emba p) r fa (m + 1)) (emba '' E₁') := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [Function.comp_apply, emba, finProj_finEmb]
        exact hgFin_eq_a x hx
      have heq_b : Set.EqOn (embb ∘ gFin ∘ finProj n)
          (extIter (embb '' E) (embb p) r fb (m + 1)) (embb '' E₁') := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [Function.comp_apply, embb, finProj_finEmb]
        exact hgFin_eq_b x hx
      have hu_a : emba u ∈ genSpan (emba '' E₁') (emba p) :=
        finEmb_image_genSpanFin ha hw1a E₁' p ▸
          ⟨u, by simpa [E₁', genSpanIterFin_add_two] using hu, rfl⟩
      have hu_b : embb u ∈ genSpan (embb '' E₁') (embb p) :=
        finEmb_image_genSpanFin hb hw1b E₁' p ▸
          ⟨u, by simpa [E₁', genSpanIterFin_add_two] using hu, rfl⟩
      have hc_a := firstOrderExt_congr_eqOn (⟨p, hp₁', rfl⟩ : emba p ∈ emba '' E₁')
        ((isDaIsometryOn_finEmb_iff ha hw1a E₁' gFin).mpr hgFin_iso) heq_a hu_a
      have hc_b := firstOrderExt_congr_eqOn (⟨p, hp₁', rfl⟩ : embb p ∈ embb '' E₁')
        ((isDaIsometryOn_finEmb_iff hb hw1b E₁' gFin).mpr hgFin_iso) heq_b hu_b
      rw [hc_b, hc_a] at hstep
      simpa only [extIter_add_two, emba, embb, fa, fb, hinter_a, hinter_b] using hstep

/-- Transport of `extTwoFin`: for any weight `a` with `∀ i < n, a i = 1`, `finEmb` intertwines
`extTwoFin E p f` with `extTwo (finEmb '' E) (finEmb p) (finEmb ∘ f ∘ finProj n)` on
`genSpanTwoFin E p`. -/
theorem finEmb_extTwoFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hw1 : ∀ i < n, a i = 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E f)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ genSpanTwoFin E p) :
    finEmb n ha hw1 (extTwoFin E p f u) =
      extTwo (finEmb n ha hw1 '' E) (finEmb n ha hw1 p) (finEmb n ha hw1 ∘ f ∘ finProj n)
        (finEmb n ha hw1 u) := by
  rw [extTwoFin_def, extIterFin, extTwo_def]
  exact extIter_finEmb_eq_aux ha hw1 (finExtendWeight_pos n) (finExtendWeight_eq_one n) hp hf
    zero_lt_one 2 u hu

/-- Transport of `firstOrderExtFin`: for any weight `a` with `∀ i < n, a i = 1`, `finEmb`
intertwines `firstOrderExtFin E p f` with `firstOrderExt` on `genSpanFin E p`. -/
theorem finEmb_firstOrderExtFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) {E : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E f)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ genSpanFin E p) :
    finEmb n ha hw1 (firstOrderExtFin E p f u) =
      firstOrderExt (finEmb n ha hw1 '' E) (finEmb n ha hw1 p)
        (finEmb n ha hw1 ∘ f ∘ finProj n) (finEmb n ha hw1 u) :=
  firstOrderExt_finEmb_eq_aux ha hw1 (finExtendWeight_pos n) (finExtendWeight_eq_one n) hp hf hu

/-- Transport of `tildeIntervalFin` under `finEmb`. -/
theorem finEmb_image_tildeIntervalFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (Λ : Finset (Fin n)) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ unitCubeFin n) :
    finEmb n ha hw1 '' tildeIntervalFin Λ p =
      tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (finEmb n ha hw1 p)
        ((finEmb_mem_unitCube_iff ha hw1 p).mpr hp) := by
  let emb := finEmb n ha hw1
  ext z
  rw [mem_image, mem_tildeIntervalSet_iff]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · by_cases hkn : k < n
      · have hi : (⟨k, hkn⟩ : Fin n) ∉ Λ := fun hmem ↦ hk ⟨⟨k, hkn⟩, hmem, rfl⟩
        simp [hkn, hx₁ ⟨k, hkn⟩ hi]
      · simp [hkn]
    · obtain ⟨i, hi, rfl⟩ := hk
      simpa [i.isLt] using hx₂ i hi
  · rintro ⟨hz₁, hz₂⟩
    have hz_sup : z ∈ WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ
        {i : ℕ | i < n} := by
      rw [WeightedLp.mem_supportSubmodule_iff]
      intro k hk
      have hk_not : k ∉ Fin.val '' (Λ : Set (Fin n)) := by
        rintro ⟨i, -, rfl⟩
        exact hk i.isLt
      rw [hz₁ k hk_not]
      have hk' : ¬ k < n := hk
      simp [hk']
    refine ⟨finProj n z, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
      finEmb_finProj_of_mem_support ha hw1 hz_sup⟩
    · have hi_not : i.1 ∉ Fin.val '' (Λ : Set (Fin n)) := by
        rintro ⟨j, hj, hij⟩
        exact hi (Fin.ext hij ▸ hj)
      rw [finProj_apply, hz₁ i.1 hi_not]
      simp [i.isLt]
    · simpa [finProj_apply] using hz₂ i.1 ⟨i, hi, rfl⟩

/-- Transport of `wholeSpaceExtFin`: `finEmb` intertwines `wholeSpaceExtFin Λ p q e'` with
`wholeSpaceExt (Fin.val '' Λ) (finEmb p) (finEmb q) e'_nat`. -/
theorem finEmb_wholeSpaceExtFin {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (Λ : Finset (Fin n)) (p q : EuclideanSpace ℝ (Fin n))
    (e' : Fin n → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    finEmb n ha hw1 (wholeSpaceExtFin Λ p q e' u) =
      wholeSpaceExt (Fin.val '' (Λ : Set (Fin n))) (finEmb n ha hw1 p) (finEmb n ha hw1 q)
        (fun k ↦ if hk : k < n then finEmb n ha hw1 (e' ⟨k, hk⟩) else 0)
        (finEmb n ha hw1 u) := by
  classical
  let emb := finEmb n ha hw1
  let e'_nat : ℕ → MaSpace a ha := fun k ↦ if hk : k < n then emb (e' ⟨k, hk⟩) else 0
  rw [wholeSpaceExtFin_def, map_add, map_sum, wholeSpaceExt_def]
  congr 1
  let S : Finset ℕ := Λ.map ⟨Fin.val, Fin.val_injective⟩
  have htsum : (∑' k : ℕ, @ite _ (k ∈ Fin.val '' (Λ : Set (Fin n))) (Classical.propDecidable _)
        (⟪emb u - emb p, orthonormalBasisVec a ha k⟫_ℝ • ((a k)⁻¹ • e'_nat k)) 0) =
      ∑ k ∈ S, @ite _ (k ∈ Fin.val '' (Λ : Set (Fin n))) (Classical.propDecidable _)
        (⟪emb u - emb p, orthonormalBasisVec a ha k⟫_ℝ • ((a k)⁻¹ • e'_nat k)) 0 := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hk' : k ∉ Fin.val '' (Λ : Set (Fin n)) := by
      rintro ⟨i, hi, rfl⟩
      exact hk (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simp [hk']
  rw [htsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_mem : i.1 ∈ Fin.val '' (Λ : Set (Fin n)) := ⟨i, hi, rfl⟩
  have hai : a i.1 = 1 := hw1 i.1 i.isLt
  have hbasis : orthonormalBasisVec a ha i.1 = emb (EuclideanSpace.single i (1 : ℝ)) := by
    rw [orthonormalBasisVec_eq_smul, hai, inv_one, one_smul, finEmb_single]
  have he'k : e'_nat i.1 = emb (e' i) := by
    simp [e'_nat, i.isLt]
  simp only [hi_mem, ite_true, Function.Embedding.coeFn_mk, map_smul]
  rw [hai, inv_one, one_smul, he'k, hbasis, ← emb.map_sub, emb.inner_map_map]

private lemma orthonormal_finEmb_nat {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) {Λ : Finset (Fin n)} {e' : Fin n → EuclideanSpace ℝ (Fin n)}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ e' i.1)) :
    Orthonormal ℝ (fun k : ↑(Fin.val '' (Λ : Set (Fin n))) ↦
      (a k.1)⁻¹ • (if hk : k.1 < n then finEmb n ha hw1 (e' ⟨k.1, hk⟩) else 0)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨k₁, i₁, hi₁, rfl⟩ ⟨k₂, i₂, hi₂, rfl⟩
  have ha₁ : a i₁.1 = 1 := hw1 i₁.1 i₁.isLt
  have ha₂ : a i₂.1 = 1 := hw1 i₂.1 i₂.isLt
  simp only [i₁.isLt, ↓reduceDIte, i₂.isLt, ha₁, ha₂, inv_one, one_smul, Fin.eta,
    (finEmb n ha hw1).inner_map_map]
  have h0 := (orthonormal_iff_ite.mp he'_orth) ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
  simpa [Subtype.ext_iff, Fin.ext_iff] using h0

end TransportIdentities

/-! ### Section 4: Repaired finite-dimensional extension theorem -/

section FiniteDimMainTheorem

/-- **Repaired embedded finite-dimensional extension theorem**: for any weight sequence `a` with
`∀ i < n, a i = 1` and `Summable (fun i ↦ a i ^ 2)`, applying `wholeSpaceExt_extension_thm` to
the embedded set `finEmb '' E₁ ⊆ MaSpace a ha` yields a $d_a$-isometry `wholeSpaceExt` on
$\mathrm{GS}^2(\tilde{J}, \mathrm{emb}(p))$ whose shift is linear and extends both
`extTwo` on $\mathrm{GS}^2(\mathrm{emb}(E_1), \mathrm{emb}(p))$ and `finEmb ∘ f ∘ finProj n` on
`finEmb '' E₁`. -/
theorem wholeSpaceExt_finEmbedded_extension_thm {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hw1 : ∀ i < n, a i = 1) (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ : Set (EuclideanSpace ℝ (Fin n))} (hE₁ : E₁ ⊆ unitCubeFin n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E₁)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E₁ f)
    {Λ : Finset (Fin n)} (hΛ : indexSetFin (genSpanTwoFin E₁ p) ⊆ (Λ : Set (Fin n)))
    {e' : Fin n → EuclideanSpace ℝ (Fin n)}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ e' i.1))
    (he'_eq : ∀ i ∈ indexSetFin (genSpanTwoFin E₁ p),
      e' i = (translationFin (-f p) ∘ extTwoFin E₁ p f ∘ translationFin p)
        (EuclideanSpace.single i (1 : ℝ)))
    (hCoord : IsCoordProdFin (genSpanTwoFin E₁ p)) :
    let emb := finEmb n ha hw1
    let E₁M := emb '' E₁
    let fM := emb ∘ f ∘ finProj n
    let ΛM := Fin.val '' (Λ : Set (Fin n))
    let e'M : ℕ → MaSpace a ha := fun k ↦ if hk : k < n then emb (e' ⟨k, hk⟩) else 0
    have hE₁M : E₁M ⊆ unitCube a ha := by
      rintro _ ⟨x, hx, rfl⟩
      exact (finEmb_mem_unitCube_iff ha hw1 x).mpr (hE₁ hx)
    have hpM : emb p ∈ E₁M := ⟨p, hp, rfl⟩
    IsDaIsometryOn (genSpanTwo (tildeIntervalSet ΛM (emb p) (hE₁M hpM)) (emb p))
        (wholeSpaceExt ΛM (emb p) (fM (emb p)) e'M) ∧
      IsLinearMap ℝ
        (fun x : genSpanTwoSubmodule (tildeIntervalSet ΛM (emb p) (hE₁M hpM)) (emb p)
            (mem_tildeIntervalSet_self ΛM (emb p) (hE₁M hpM)) ↦
          (translation (-fM (emb p)) ∘ wholeSpaceExt ΛM (emb p) (fM (emb p)) e'M ∘
            translation (emb p)) x.1) ∧
      genSpanTwo E₁M (emb p) ⊆ genSpanTwo (tildeIntervalSet ΛM (emb p) (hE₁M hpM)) (emb p) ∧
      Set.EqOn (wholeSpaceExt ΛM (emb p) (fM (emb p)) e'M) (extTwo E₁M (emb p) fM)
        (genSpanTwo E₁M (emb p)) ∧
      Set.EqOn (wholeSpaceExt ΛM (emb p) (fM (emb p)) e'M) fM E₁M := by
  intro emb E₁M fM ΛM e'M hE₁M hpM
  have hfM : IsDaIsometryOn E₁M fM := (isDaIsometryOn_finEmb_iff ha hw1 E₁ f).mpr hf
  have hΛM : indexSet (genSpanTwo E₁M (emb p)) ⊆ ΛM := by
    rw [← finEmb_image_genSpanTwoFin ha hw1, indexSet_finEmb_image ha hw1]
    exact Set.image_mono hΛ
  have he'M_orth : Orthonormal ℝ (fun i : ΛM ↦ (a i.1)⁻¹ • e'M i.1) :=
    orthonormal_finEmb_nat ha hw1 he'_orth
  have he'M_eq : ∀ k ∈ indexSet (genSpanTwo E₁M (emb p)),
      e'M k = (translation (-fM (emb p)) ∘ extTwo E₁M (emb p) fM ∘ translation (emb p))
        (basisVec a ha k) := by
    intro k hk
    rw [← finEmb_image_genSpanTwoFin ha hw1, indexSet_finEmb_image ha hw1] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    have hidx : i.1 ∈ indexSet (genSpanTwo E₁M (emb p)) := by
      rw [← finEmb_image_genSpanTwoFin ha hw1, indexSet_finEmb_image ha hw1]
      exact ⟨i, hi, rfl⟩
    have hmem_span_M : emb p + basisVec a ha i.1 ∈ genSpanTwo E₁M (emb p) := by
      simpa only [one_smul] using
        add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo hpM hidx (mem_genSpanTwo_self hpM) 1
    have hmem_span_fin : p + EuclideanSpace.single i (1 : ℝ) ∈ genSpanTwoFin E₁ p := by
      rw [← finEmb_image_genSpanTwoFin ha hw1] at hmem_span_M
      obtain ⟨w, hw, hweq⟩ := hmem_span_M
      have hsame : emb (p + EuclideanSpace.single i (1 : ℝ)) = emb w := by
        rw [map_add, finEmb_single]; exact hweq.symm
      rwa [emb.injective hsame]
    have he'_i : e'M i.1 = emb (e' i) := by simp [e'M, i.isLt]
    rw [he'_i, he'_eq i hi]
    simp only [Function.comp_apply, translationFin_apply, translation_apply]
    rw [map_add, map_neg, add_comm (EuclideanSpace.single i (1 : ℝ)) p,
      finEmb_extTwoFin ha hw1 hp hf hmem_span_fin, map_add, finEmb_single,
      add_comm (emb p) (basisVec a ha i.1)]
    simp only [emb, E₁M, fM, Function.comp_apply, finProj_finEmb]
  have hCoordM : IsCoordProd (genSpanTwo E₁M (emb p)) := by
    rw [← finEmb_image_genSpanTwoFin ha hw1]
    exact (isCoordProdFin_iff_isCoordProd ha hw1 _).mp hCoord
  exact wholeSpaceExt_extension_thm hsum hE₁M hpM hfM hΛM he'M_orth he'M_eq hCoordM

/-- **Repaired intrinsic finite-dimensional extension theorem**: under
`IsCoordProdFin (genSpanTwoFin E₁ p)`, `wholeSpaceExtFin Λ p (f p) e'` is an isometry on
$\mathrm{GS}^2(\tilde{J}, p) \subseteq \mathbb{R}^n$, its shifted counterpart is linear on
`genSpanTwoFinSubmodule (tildeIntervalFin Λ p) p _`, $\mathrm{GS}^2(E_1, p) \subseteq
\mathrm{GS}^2(\tilde{J}, p)$, and `wholeSpaceExtFin` extends both `extTwoFin E₁ p f` on
$\mathrm{GS}^2(E_1, p)$ and `f` on $E_1$. -/
theorem wholeSpaceExtFin_extension_thm {n : ℕ}
    {E₁ : Set (EuclideanSpace ℝ (Fin n))} (hE₁ : E₁ ⊆ unitCubeFin n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ E₁)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsEucIsometryOn E₁ f)
    {Λ : Finset (Fin n)} (hΛ : indexSetFin (genSpanTwoFin E₁ p) ⊆ (Λ : Set (Fin n)))
    {e' : Fin n → EuclideanSpace ℝ (Fin n)}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ e' i.1))
    (he'_eq : ∀ i ∈ indexSetFin (genSpanTwoFin E₁ p),
      e' i = (translationFin (-f p) ∘ extTwoFin E₁ p f ∘ translationFin p)
        (EuclideanSpace.single i (1 : ℝ)))
    (hCoord : IsCoordProdFin (genSpanTwoFin E₁ p)) :
    IsEucIsometryOn (genSpanTwoFin (tildeIntervalFin Λ p) p) (wholeSpaceExtFin Λ p (f p) e') ∧
      IsLinearMap ℝ
        (fun x : genSpanTwoFinSubmodule (tildeIntervalFin Λ p) p
            (mem_tildeIntervalFin_self Λ (hE₁ hp)) ↦
          (translationFin (-f p) ∘ wholeSpaceExtFin Λ p (f p) e' ∘ translationFin p) x.1) ∧
      genSpanTwoFin E₁ p ⊆ genSpanTwoFin (tildeIntervalFin Λ p) p ∧
      Set.EqOn (wholeSpaceExtFin Λ p (f p) e') (extTwoFin E₁ p f) (genSpanTwoFin E₁ p) ∧
      Set.EqOn (wholeSpaceExtFin Λ p (f p) e') f E₁ := by
  let ha := finExtendWeight_pos n
  let hw1 := finExtendWeight_eq_one n
  let hsum := summable_finExtendWeight_sq n
  let emb := finEmb n ha hw1
  have hmain := wholeSpaceExt_finEmbedded_extension_thm ha hw1 hsum hE₁ hp hf hΛ he'_orth he'_eq
    hCoord
  have hJ : emb '' tildeIntervalFin Λ p =
      tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (emb p)
        ((finEmb_mem_unitCube_iff ha hw1 p).mpr (hE₁ hp)) :=
    finEmb_image_tildeIntervalFin ha hw1 Λ (hE₁ hp)
  have hG : ∀ u : EuclideanSpace ℝ (Fin n),
      emb (wholeSpaceExtFin Λ p (f p) e' u) =
        wholeSpaceExt (Fin.val '' (Λ : Set (Fin n))) (emb p) (emb (f p))
          (fun k ↦ if hk : k < n then emb (e' ⟨k, hk⟩) else 0) (emb u) :=
    fun u ↦ finEmb_wholeSpaceExtFin ha hw1 Λ p (f p) e' u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    have huM : emb u ∈ genSpanTwo (tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (emb p)
        ((finEmb_mem_unitCube_iff ha hw1 p).mpr (hE₁ hp))) (emb p) := by
      rw [← hJ, ← finEmb_image_genSpanTwoFin ha hw1]; exact ⟨u, hu, rfl⟩
    have hvM : emb v ∈ genSpanTwo (tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (emb p)
        ((finEmb_mem_unitCube_iff ha hw1 p).mpr (hE₁ hp))) (emb p) := by
      rw [← hJ, ← finEmb_image_genSpanTwoFin ha hw1]; exact ⟨v, hv, rfl⟩
    have hdist := hmain.1 (emb u) huM (emb v) hvM
    simpa only [← emb.isometry.dist_eq, hG u, hG v, Function.comp_apply, finProj_finEmb] using
      hdist
  · refine { map_add := fun x y ↦ ?_, map_smul := fun c x ↦ ?_ }
    · have hxM : emb x.1 ∈ genSpanTwoSubmodule
          (tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (emb p)
            ((finEmb_mem_unitCube_iff ha hw1 p).mpr (hE₁ hp)))
          (emb p) (mem_tildeIntervalSet_self _ _ _) := by
        rw [mem_genSpanTwoSubmodule_iff, ← map_add, ← hJ, ← finEmb_image_genSpanTwoFin ha hw1]
        exact ⟨p + x.1, (mem_genSpanTwoFinSubmodule_iff _ _ _ _).mp x.2, rfl⟩
      have hyM : emb y.1 ∈ genSpanTwoSubmodule
          (tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (emb p)
            ((finEmb_mem_unitCube_iff ha hw1 p).mpr (hE₁ hp)))
          (emb p) (mem_tildeIntervalSet_self _ _ _) := by
        rw [mem_genSpanTwoSubmodule_iff, ← map_add, ← hJ, ← finEmb_image_genSpanTwoFin ha hw1]
        exact ⟨p + y.1, (mem_genSpanTwoFinSubmodule_iff _ _ _ _).mp y.2, rfl⟩
      have hadd := hmain.2.1.map_add ⟨emb x.1, hxM⟩ ⟨emb y.1, hyM⟩
      apply emb.injective
      simp only [Function.comp_apply, translationFin_apply, Submodule.coe_add, map_add, map_neg,
        hG, translation_apply, finProj_finEmb, emb] at hadd ⊢
      exact hadd
    · have hxM : emb x.1 ∈ genSpanTwoSubmodule
          (tildeIntervalSet (Fin.val '' (Λ : Set (Fin n))) (emb p)
            ((finEmb_mem_unitCube_iff ha hw1 p).mpr (hE₁ hp)))
          (emb p) (mem_tildeIntervalSet_self _ _ _) := by
        rw [mem_genSpanTwoSubmodule_iff, ← map_add, ← hJ, ← finEmb_image_genSpanTwoFin ha hw1]
        exact ⟨p + x.1, (mem_genSpanTwoFinSubmodule_iff _ _ _ _).mp x.2, rfl⟩
      have hsmul := hmain.2.1.map_smul c ⟨emb x.1, hxM⟩
      apply emb.injective
      simp only [Function.comp_apply, translationFin_apply, Submodule.coe_smul, map_add, map_neg,
        map_smul, hG, translation_apply, finProj_finEmb, emb] at hsmul ⊢
      exact hsmul
  · intro u hu
    have huM : emb u ∈ genSpanTwo (emb '' E₁) (emb p) :=
      finEmb_image_genSpanTwoFin ha hw1 E₁ p ▸ ⟨u, hu, rfl⟩
    have huJ := hmain.2.2.1 huM
    rw [← hJ, ← finEmb_image_genSpanTwoFin ha hw1] at huJ
    obtain ⟨w, hw, hweq⟩ := huJ
    rwa [← emb.injective hweq]
  · intro u hu
    have huM : emb u ∈ genSpanTwo (emb '' E₁) (emb p) :=
      finEmb_image_genSpanTwoFin ha hw1 E₁ p ▸ ⟨u, hu, rfl⟩
    have heq := hmain.2.2.2.1 huM
    apply emb.injective
    rw [hG u, finEmb_extTwoFin ha hw1 hp hf hu]
    simpa only [Function.comp_apply, finProj_finEmb] using heq
  · intro u hu
    have heq := hmain.2.2.2.2 ⟨u, hu, rfl⟩
    apply emb.injective
    rw [hG u]
    simpa only [Function.comp_apply, finProj_finEmb] using heq

end FiniteDimMainTheorem

/-! ### Section 5: Concrete two-dimensional joint non-vacuity witness -/

section FiniteDimWitness

/-- Two-dimensional bounded witness set `{x ∈ [0, 1]^2 | x 0 = 0}` certifying simultaneous
satisfiability of all hypotheses in `wholeSpaceExtFin_extension_thm` and
`wholeSpaceExt_finEmbedded_extension_thm` (with `n = 2`). -/
def witnessSetFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ unitCubeFin 2 ∧ x 0 = 0}

/-- `0` belongs to `witnessSetFin2`. -/
theorem zero_mem_witnessSetFin2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessSetFin2 :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- `witnessSetFin2` lies in `unitCubeFin 2`. -/
theorem witnessSetFin2_subset_unitCubeFin : witnessSetFin2 ⊆ unitCubeFin 2 :=
  fun _ hx ↦ hx.1

/-- The standard unit vector `e₁` belongs to `witnessSetFin2`. -/
theorem single_one_mem_witnessSetFin2 :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ witnessSetFin2 :=
  ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩

/-- `witnessSetFin2` is nontrivial (has at least two points). -/
theorem nontrivial_witnessSetFin2 : witnessSetFin2.Nontrivial := by
  refine ⟨0, zero_mem_witnessSetFin2, EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    single_one_mem_witnessSetFin2, fun h ↦ ?_⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  simp at h1

/-- Exact characterization `genSpanTwoFin witnessSetFin2 0 = {x | x 0 = 0}`. -/
theorem genSpanTwoFin_witnessSetFin2_eq :
    genSpanTwoFin witnessSetFin2 0 = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := by
  let emb := finEmb 2 (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
  let K : Set (MaSpace (finExtendWeight 2) (finExtendWeight_pos 2)) :=
    {z | z 0 = 0 ∧ ∀ k, 2 ≤ k → z k = 0}
  have hK_closed : IsClosed K := by
    have hEq : K = (fun z : MaSpace (finExtendWeight 2) (finExtendWeight_pos 2) ↦ z 0) ⁻¹' {0} ∩
        ⋂ k : ℕ, ⋂ (_ : 2 ≤ k),
          (fun z : MaSpace (finExtendWeight 2) (finExtendWeight_pos 2) ↦ z k) ⁻¹' {0} := by
      ext z; simp [K]
    rw [hEq]
    have heval : ∀ k : ℕ,
        Continuous (fun z : MaSpace (finExtendWeight 2) (finExtendWeight_pos 2) ↦ z k) :=
      fun k ↦ (continuous_apply k).comp continuous_coe_maSpace
    exact (isClosed_singleton.preimage (heval 0)).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage (heval k))
  have hGS_sub : genSpan (emb '' witnessSetFin2) (emb 0) ⊆ K := by
    intro u hu
    obtain ⟨m, xRep, α, hxRep, hlim⟩ := (mem_genSpan_iff _ _ _).mp hu
    have hseq : ∀ N : ℕ,
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - emb 0)) ∈ K := by
      intro N
      have hcoord : ∀ j' : Fin (m + 1), ∀ l : ℕ, xRep j' l ∈ K := fun j' l ↦ by
        obtain ⟨x, hx, hxq⟩ := hxRep j' l
        rw [← hxq]
        refine ⟨by simpa [emb] using hx.2, fun k hk ↦ ?_⟩
        have hk2 : ¬ (k < 2) := by omega
        simp [emb, hk2]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [WeightedLp.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [WeightedLp.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [WeightedLp.smul_apply, WeightedLp.sub_apply, (hcoord i j).1, emb.map_zero,
          WeightedLp.zero_apply, sub_zero, smul_zero]
      · rw [WeightedLp.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [WeightedLp.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [WeightedLp.smul_apply, WeightedLp.sub_apply, (hcoord i j).2 k hk, emb.map_zero,
          WeightedLp.zero_apply, sub_zero, smul_zero]
    have hlim' : Tendsto
        (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - emb 0))
        atTop (nhds u) := by
      simpa using hlim
    exact hK_closed.mem_of_tendsto hlim' (Eventually.of_forall hseq)
  ext x
  constructor
  · intro hx
    have hxM : emb x ∈ genSpanTwo (emb '' witnessSetFin2) (emb 0) :=
      finEmb_image_genSpanTwoFin (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
        witnessSetFin2 0 ▸ ⟨x, hx, rfl⟩
    rw [genSpanTwo_eq_closure (⟨0, zero_mem_witnessSetFin2, rfl⟩ : emb 0 ∈ emb '' witnessSetFin2)]
      at hxM
    have hxK := (closure_minimal hGS_sub hK_closed) hxM
    simpa [emb] using hxK.1
  · intro hx
    have hx_eq : x = x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i
      · have hx0 : x 0 = 0 := hx
        simp [hx0]
      · simp
    have hmemM : emb x ∈ genSpanTwo (emb '' witnessSetFin2) (emb 0) := by
      have hrep : emb x ∈ genSpan (emb '' witnessSetFin2) (emb 0) := by
        rw [hx_eq, map_zero, mem_genSpan_iff, sub_zero]
        refine ⟨0, fun _ j ↦ if j = 0 then emb (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) else 0,
          fun _ j ↦ if j = 0 then x 1 else 0, fun _ j ↦ ?_, ?_⟩
        · dsimp only; split_ifs
          · exact ⟨_, single_one_mem_witnessSetFin2, rfl⟩
          · exact ⟨0, zero_mem_witnessSetFin2, emb.map_zero⟩
        · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
          have hsplit : Finset.range N = insert 0 ((Finset.range N).erase 0) :=
            (Finset.insert_erase (Finset.mem_range.mpr hN)).symm
          rw [Fin.sum_univ_one]
          dsimp only
          rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
          have hrest : ∑ j ∈ (Finset.range N).erase 0,
              ((if j = 0 then x 1 else 0) •
                ((if j = 0 then emb (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) else 0) - 0)) =
              0 := Finset.sum_eq_zero fun j hj ↦ by
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
            simp [hj0]
          rw [hrest, add_zero]
          simp [← map_smul]
      exact genSpan_subset_genSpanTwo
        (⟨0, zero_mem_witnessSetFin2, rfl⟩ : emb 0 ∈ emb '' witnessSetFin2) hrep
    rw [← finEmb_image_genSpanTwoFin (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)] at hmemM
    obtain ⟨w, hw, hweq⟩ := hmemM
    rwa [← emb.injective hweq]

/-- `indexSetFin (genSpanTwoFin witnessSetFin2 0) = {(1 : Fin 2)}`. -/
theorem indexSetFin_genSpanTwoFin_witnessSetFin2 :
    indexSetFin (genSpanTwoFin witnessSetFin2 0) = {(1 : Fin 2)} := by
  ext i
  rw [mem_indexSetFin_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, α, hα, hx'⟩
    rw [genSpanTwoFin_witnessSetFin2_eq] at hx hx'
    fin_cases i
    · have h0 : x 0 = 0 := hx
      have h0' : (x + α • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := hx'
      have hα0 : α = 0 := by simpa [h0] using h0'
      exact False.elim (hα hα0)
    · rfl
  · rintro rfl
    refine ⟨0, ?_, 1, one_ne_zero, ?_⟩ <;> rw [genSpanTwoFin_witnessSetFin2_eq]
    · rfl
    · simp

/-- `IsCoordProdFin (genSpanTwoFin witnessSetFin2 0)` holds. -/
theorem isCoordProdFin_genSpanTwoFin_witnessSetFin2 :
    IsCoordProdFin (genSpanTwoFin witnessSetFin2 0) := by
  intro x hx y hy i
  rw [genSpanTwoFin_witnessSetFin2_eq] at hx hy ⊢
  fin_cases i
  · have hx0 : x 0 = 0 := hx
    have hy0 : y 0 = 0 := hy
    change (x + (y 0 - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0
    simp [hx0, hy0]
  · change (x + (y 1 - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
    have hx0 : x 0 = 0 := hx
    simp [hx0]

/-- Simultaneous joint non-vacuity certificate for `wholeSpaceExtFin_extension_thm` on
`witnessSetFin2 ⊆ [0, 1]^2` with `p = 0`, `f = id`, `Λ = Finset.univ`, and standard basis
`e' i = EuclideanSpace.single i (1 : ℝ)`. -/
theorem wholeSpaceExtFin_witness_joint_nonvacuity :
    witnessSetFin2 ⊆ unitCubeFin 2 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessSetFin2 ∧
      IsEucIsometry witnessSetFin2 witnessSetFin2 id ∧
      Set.SurjOn id witnessSetFin2 witnessSetFin2 ∧
      witnessSetFin2.Nontrivial ∧
      indexSetFin (genSpanTwoFin witnessSetFin2 0) ⊂ (Finset.univ : Finset (Fin 2)) ∧
      Orthonormal ℝ (fun i : (Finset.univ : Finset (Fin 2)) ↦
        EuclideanSpace.single i.1 (1 : ℝ)) ∧
      (∀ i ∈ indexSetFin (genSpanTwoFin witnessSetFin2 0),
        EuclideanSpace.single i (1 : ℝ) =
          (translationFin (-id (0 : EuclideanSpace ℝ (Fin 2))) ∘
            extTwoFin witnessSetFin2 0 id ∘ translationFin 0)
            (EuclideanSpace.single i (1 : ℝ))) ∧
      IsCoordProdFin (genSpanTwoFin witnessSetFin2 0) ∧
      wholeSpaceExtFin Finset.univ 0 0 (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) = id := by
  have hiso : IsEucIsometry witnessSetFin2 witnessSetFin2 id :=
    ⟨Set.mapsTo_id _, fun _ _ _ _ ↦ rfl⟩
  have horth : Orthonormal ℝ (fun i : (Finset.univ : Finset (Fin 2)) ↦
      EuclideanSpace.single i.1 (1 : ℝ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hsub : indexSetFin (genSpanTwoFin witnessSetFin2 0) ⊂ (Finset.univ : Finset (Fin 2)) := by
    rw [indexSetFin_genSpanTwoFin_witnessSetFin2]
    refine ⟨fun _ _ ↦ Finset.mem_univ _, fun h ↦ ?_⟩
    have h0 := h (Finset.mem_univ (0 : Fin 2))
    simp at h0
  refine ⟨witnessSetFin2_subset_unitCubeFin, zero_mem_witnessSetFin2, hiso,
    Set.surjOn_id _, nontrivial_witnessSetFin2, hsub, horth, ?_,
    isCoordProdFin_genSpanTwoFin_witnessSetFin2, ?_⟩
  · intro i hi
    rw [indexSetFin_genSpanTwoFin_witnessSetFin2, Set.mem_singleton_iff] at hi
    subst hi
    let emb := finEmb 2 (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
        genSpanTwoFin witnessSetFin2 0 := by
      rw [genSpanTwoFin_witnessSetFin2_eq]
      simp
    have heq := finEmb_extTwoFin (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
      zero_mem_witnessSetFin2 hiso.2 hmem
    have hid : emb (extTwoFin witnessSetFin2 0 id
        (0 + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        emb (0 + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      rw [heq]
      have hmemM : emb (0 + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
          genSpanTwo (emb '' witnessSetFin2) (emb 0) :=
        finEmb_image_genSpanTwoFin (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
          witnessSetFin2 0 ▸ ⟨_, hmem, rfl⟩
      have h1 : emb (0 + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
          emb '' witnessSetFin2 :=
        ⟨_, by simpa using single_one_mem_witnessSetFin2, rfl⟩
      rw [extTwo_apply_of_mem (⟨0, zero_mem_witnessSetFin2, rfl⟩ : emb 0 ∈ emb '' witnessSetFin2)
        ((isDaIsometryOn_finEmb_iff _ _ _ _).mpr hiso.2) h1]
      dsimp only [Function.comp_def, id_eq, emb]
      rw [finProj_finEmb]
    have hval := emb.injective hid
    simp only [Function.comp_apply, translationFin_apply, id_eq, neg_zero]
    simpa [zero_add] using hval.symm
  · funext u
    rw [wholeSpaceExtFin_def, zero_add, sub_zero, id_eq]
    ext i
    simp only [EuclideanSpace.inner_single_right]
    fin_cases i <;> simp

end FiniteDimWitness

end Papers.arxiv_2112_13563
