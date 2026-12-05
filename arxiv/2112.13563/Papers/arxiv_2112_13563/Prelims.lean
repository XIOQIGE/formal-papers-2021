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

public import PaperLib.Analysis.SequenceSpace.WeightedHilbert
public import TauCeti.Analysis.InnerProductSpace.Isometry

/-!
# Weighted Hilbert Spaces, $d_a$-Isometries, First-Order Spans, and Index Sets

This module formalizes Sections 2 and 3 of Soon-Mo Jung, *"Extension of isometries in real
Hilbert spaces"* (`arXiv:2112.13563v1`).

We realize the weighted Hilbert space $M_a$ on $\mathbb{N}$ via `SequenceSpace.WeightedLp 2 a ha ℝ`
(with canonical `InnerProductSpace ℝ` and `CompleteSpace` instances), establish the
coordinate-inclusion and Hausdorff properties, formalize $d_a$-isometries,
translations, the first-order generalized linear span $\mathrm{GS}(E, p)$ via joint limits of
$m$-row partial sums, the index set $\Lambda(E)$, the coordinate-product repair of Lemma 3.2
(together with the unconditional $\Leftarrow$ direction), and inner-product preservation via
`TauCeti.real_inner_map_map_of_dist_map_eq`.

## Main declarations

* `Papers.arxiv_2112_13563.MaSpace`, `basisVec`, `orthonormalBasisVec`, `unitCube`:
  the weighted sequence Hilbert space $M_a$, coordinate basis vectors $e_i$, normalized
  Hilbert-basis vectors $a_i^{-1} e_i$, and Hilbert cube $[0, 1]^{\mathbb{N}} \cap M_a$.
* `Papers.arxiv_2112_13563.mem_maSpace_iff_summable_sq`,
  `Papers.arxiv_2112_13563.continuous_coe_maSpace`,
  `Papers.arxiv_2112_13563.t2Space_coe_maSpace`: Hilbert-space norm/membership criteria and
  Hausdorff embedding into $\mathbb{R}^\mathbb{N}$.
* `Papers.arxiv_2112_13563.IsDaIsometry`, `IsDaIsometryOn`, `AreDaIsometric`, `translation`:
  $d_a$-isometries between subsets of $M_a$ and translations $T_c(x) = x + c$.
* `Papers.arxiv_2112_13563.IsGenSpanRep`, `genSpan`, `genSpanSubmodule`: first-order
  generalized linear span $\mathrm{GS}(E, p)$ and its shifted vector-space structure.
* `Papers.arxiv_2112_13563.indexSet`, `IsDegenerate`, `IsNonDegenerate`,
  `add_smul_basisVec_mem_genSpan`, `notMem_indexSet_of_forall_coord_eq`,
  `notMem_indexSet_iff_forall_coord_eq_of_isCoordProd`, `inner_translatedMap_eq`:
  index sets and inner-product preservation for shifted $d_a$-isometries.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Sections 2 and 3):
  - `rem:new2.1`: `mem_maSpace_iff_summable_sq`, `norm_sq_eq_tsum_maSpace`
  - `def:1.1`: `IsDaIsometry`, `AreDaIsometric`
  - `rem:2.1`: `continuous_coe_maSpace`, `t2Space_coe_maSpace`
  - `def:2.3`: `translation`
  - `def:gls`: `IsGenSpanRep`, `genSpan`, `genSpanSubmodule`
  - `def:Lambda`: `indexSet`, `IsDegenerate`, `IsNonDegenerate`
  - `lem:2018-9-18`: `add_smul_basisVec_mem_genSpan`
  - `lem:doolset` (repaired): `notMem_indexSet_of_forall_coord_eq`,
    `notMem_indexSet_iff_forall_coord_eq_of_isCoordProd`
  - `lem:new2`: `inner_translatedMap_eq`

## Formalization Notes

* Lemma 3.2 (`lem:doolset`) asserts $i \notin \Lambda(E) \iff \forall x \in \mathrm{GS}(E, p),
  x_i = p_i$ for general bounded sets $E \subseteq M_a$. The implication $(\Leftarrow)$ holds
  unconditionally, whereas $(\Rightarrow)$ requires the coordinate-product closure property
  `IsCoordProd E` (verified by basic cylinders and intervals, false on diagonal two-point sets;
  see `README.md#formalization-notes`).
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

/-! ### Section 1: Weighted Hilbert space $M_a$, basis vectors, and Hilbert cube -/

section MaSpaceAPI

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-- The weighted Hilbert sequence space $M_a = \ell^2_a(\mathbb{N}, \mathbb{R})$ with
inner product $\langle x, y \rangle_a = \sum_{i=0}^\infty a_i^2 x_i y_i$. -/
abbrev MaSpace (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) : Type :=
  WeightedLp 2 a ha ℝ

/-- The $i$-th standard coordinate vector $e_i \in M_a$ (`1` at coordinate `i`, `0` elsewhere). -/
def basisVec (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (i : ℕ) : MaSpace a ha :=
  WeightedLp.single 2 i (1 : ℝ)

/-- Coordinate evaluation of `basisVec`. -/
@[simp, grind =]
theorem basisVec_apply (i j : ℕ) :
    basisVec a ha i j = if j = i then (1 : ℝ) else 0 := by
  by_cases h : j = i
  · subst h
    simp [basisVec]
  · simp [basisVec, WeightedLp.single_apply_ne i (1 : ℝ) h, h]

/-- Norm of `basisVec a ha i`: `‖e_i‖ = a i`. -/
@[simp]
theorem norm_basisVec (i : ℕ) : ‖basisVec a ha i‖ = a i := by
  rw [basisVec, WeightedLp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]

/-- Inner product of `basisVec a ha i` with `x : MaSpace a ha`. -/
@[simp]
theorem inner_basisVec_left (i : ℕ) (x : MaSpace a ha) :
    ⟪basisVec a ha i, x⟫_ℝ = a i ^ 2 * x i := by
  rw [basisVec, WeightedLp.inner_single_left]
  simp

/-- Inner product of `x : MaSpace a ha` with `basisVec a ha i`. -/
@[simp]
theorem inner_basisVec_right (x : MaSpace a ha) (i : ℕ) :
    ⟪x, basisVec a ha i⟫_ℝ = a i ^ 2 * x i := by
  rw [real_inner_comm, inner_basisVec_left]

/-- Inner product of two coordinate basis vectors `basisVec a ha i` and `basisVec a ha j`. -/
theorem inner_basisVec_basisVec (i j : ℕ) :
    ⟪basisVec a ha i, basisVec a ha j⟫_ℝ = if i = j then a i ^ 2 else 0 := by
  rw [inner_basisVec_left, basisVec_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [Ne.symm h]

/-- The normalized coordinate basis vector $a_i^{-1} e_i$ in $M_a$. -/
def orthonormalBasisVec (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (i : ℕ) : MaSpace a ha :=
  WeightedLp.weightedUnitVec ℝ a ha i

/-- Expressing `orthonormalBasisVec a ha i` as `(a i)⁻¹ • basisVec a ha i`. -/
theorem orthonormalBasisVec_eq_smul (i : ℕ) :
    orthonormalBasisVec a ha i = (a i)⁻¹ • basisVec a ha i :=
  rfl

/-- Expressing `basisVec a ha i` as `a i • orthonormalBasisVec a ha i`. -/
theorem basisVec_eq_smul_orthonormalBasisVec (i : ℕ) :
    basisVec a ha i = a i • orthonormalBasisVec a ha i := by
  rw [orthonormalBasisVec_eq_smul, smul_smul, mul_inv_cancel₀ (ha i).ne', one_smul]

/-- Coordinate evaluation of `orthonormalBasisVec`. -/
@[simp, grind =]
theorem orthonormalBasisVec_apply (i j : ℕ) :
    orthonormalBasisVec a ha i j = if j = i then (a i)⁻¹ else 0 := by
  simp [orthonormalBasisVec]

/-- Orthonormality of `orthonormalBasisVec a ha` in `MaSpace a ha`. -/
theorem orthonormal_orthonormalBasisVec : Orthonormal ℝ (orthonormalBasisVec a ha) :=
  WeightedLp.orthonormal_weightedUnitVec ℝ a ha

/-- Inner product of `orthonormalBasisVec a ha i` with `x : MaSpace a ha`. -/
@[simp]
theorem inner_orthonormalBasisVec_left (i : ℕ) (x : MaSpace a ha) :
    ⟪orthonormalBasisVec a ha i, x⟫_ℝ = a i * x i := by
  rw [orthonormalBasisVec_eq_smul, inner_smul_left, inner_basisVec_left]
  simp only [conj_trivial]
  have hne : a i ≠ 0 := (ha i).ne'
  field_simp [hne]

/-- Inner product of `x : MaSpace a ha` with `orthonormalBasisVec a ha i`. -/
@[simp]
theorem inner_orthonormalBasisVec_right (x : MaSpace a ha) (i : ℕ) :
    ⟪x, orthonormalBasisVec a ha i⟫_ℝ = a i * x i := by
  rw [real_inner_comm, inner_orthonormalBasisVec_left]

/-- Unconditional expansion of `x : MaSpace a ha` in the canonical Hilbert basis. -/
theorem hasSum_orthonormalBasisVec (x : MaSpace a ha) :
    HasSum (fun i ↦ ⟪x, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) x := by
  refine (WeightedLp.hasSum_weightedUnitVec ℝ a ha x).congr_fun fun i ↦ ?_
  rw [inner_orthonormalBasisVec_right]
  rfl

/-- Unconditional expansion of `x : MaSpace a ha` along `basisVec a ha i`. -/
theorem hasSum_basisVec (x : MaSpace a ha) :
    HasSum (fun i ↦ x i • basisVec a ha i) x :=
  WeightedLp.hasSum_single_smul ℝ a ha x

/-- Coordinate-series characterization of membership in $M_a$. -/
theorem mem_maSpace_iff_summable_sq (x : ℕ → ℝ) :
    Memℓp (fun i ↦ a i * ‖x i‖) 2 ↔ Summable (fun i ↦ a i ^ 2 * x i ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Exact squared-norm series formula $\|x\|_a^2 = \sum_{i=0}^\infty a_i^2 x_i^2$. -/
theorem norm_sq_eq_tsum_maSpace (x : MaSpace a ha) :
    ‖x‖ ^ 2 = ∑' i : ℕ, a i ^ 2 * x i ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using WeightedLp.norm_sq_eq_tsum x

/-- Coordinatewise bound `|x i - y i| ≤ (a i)⁻¹ * ‖x - y‖`. -/
theorem abs_sub_le_inv_mul_norm (x y : MaSpace a ha) (i : ℕ) :
    |x i - y i| ≤ (a i)⁻¹ * ‖x - y‖ := by
  have h := WeightedLp.norm_apply_le_div (p := (2 : ℝ≥0∞)) (by norm_num) (x - y) i
  simpa [Real.norm_eq_abs, WeightedLp.sub_apply, div_eq_mul_inv, mul_comm] using h

/-- Continuous coordinate-projection embedding of $M_a$ into $\mathbb{R}^{\mathbb{N}}$ endowed
with the product topology. -/
theorem continuous_coe_maSpace :
    Continuous (fun x : MaSpace a ha ↦ (x : ℕ → ℝ)) :=
  continuous_pi fun i ↦ (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) i).continuous

/-- $(M_a, \mathcal{T}_a)$ is Hausdorff via its continuous injection into the product space
$\mathbb{R}^{\mathbb{N}}$. -/
theorem t2Space_coe_maSpace : T2Space (MaSpace a ha) :=
  T2Space.of_injective_continuous DFunLike.coe_injective continuous_coe_maSpace

/-- The Hilbert cube $I^\omega = \prod_{i=0}^\infty [0, 1]$ intersected with $M_a$. -/
def unitCube (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) : Set (MaSpace a ha) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff (x : MaSpace a ha) :
    x ∈ unitCube a ha ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Every sequence `x : ℕ → [0, 1]` embeds into `unitCube a ha` when `∑ i, a i ^ 2 < ∞`. -/
theorem mem_unitCube_ofUnitIntervalSeq (hsum : Summable fun i ↦ a i ^ 2)
    (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    WeightedLp.ofUnitIntervalSeq ha hsum x hx ∈ unitCube a ha :=
  fun i ↦ by simp [hx i]

/-- Uniform norm bound on `unitCube a ha` whenever `∑ i, a i ^ 2 < ∞`. -/
theorem isBounded_unitCube (hsum : Summable fun i ↦ a i ^ 2) :
    Bornology.IsBounded (unitCube a ha) := by
  refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨Real.sqrt (∑' i, a i ^ 2) + 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ ∑' i, a i ^ 2 := by
    rw [norm_sq_eq_tsum_maSpace]
    have hsum_x : Summable fun i : ℕ ↦ a i ^ 2 * x i ^ 2 := by
      have h := WeightedLp.summable_mul_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) x
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, Real.norm_eq_abs, sq_abs] using h
    refine hsum_x.tsum_le_tsum (fun i ↦ ?_) hsum
    have hxi : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩
    have hxsq : x i ^ 2 ≤ 1 := by
      rw [← sq_abs]
      calc |x i| ^ 2 ≤ 1 ^ 2 := by gcongr
        _ = 1 := one_pow 2
    simpa using mul_le_mul_of_nonneg_left hxsq (sq_nonneg (a i))
  have hle : ‖x‖ ≤ Real.sqrt (∑' i, a i ^ 2) := Real.le_sqrt_of_sq_le hsq
  linarith

end MaSpaceAPI

/-! ### Section 2: $d_a$-Isometries and translations -/

section Isometries

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-- Distance preservation of `f` on `E₁ ⊆ M_a`. -/
def IsDaIsometryOn (E₁ : Set (MaSpace a ha)) (f : MaSpace a ha → MaSpace a ha) : Prop :=
  ∀ x ∈ E₁, ∀ y ∈ E₁, dist (f x) (f y) = dist x y

/-- Unfolding lemma for `IsDaIsometryOn`. -/
@[simp]
theorem isDaIsometryOn_iff (E₁ : Set (MaSpace a ha)) (f : MaSpace a ha → MaSpace a ha) :
    IsDaIsometryOn E₁ f ↔ ∀ x ∈ E₁, ∀ y ∈ E₁, dist (f x) (f y) = dist x y :=
  Iff.rfl

/-- A function $f : E_1 \to E_2$ is a $d_a$-isometry when $f(E_1) \subseteq E_2$ and
$d_a(f(x), f(y)) = d_a(x, y)$ for all $x, y \in E_1$. -/
def IsDaIsometry (E₁ E₂ : Set (MaSpace a ha)) (f : MaSpace a ha → MaSpace a ha) : Prop :=
  Set.MapsTo f E₁ E₂ ∧ IsDaIsometryOn E₁ f

/-- Unfolding lemma for `IsDaIsometry`. -/
@[simp]
theorem isDaIsometry_iff (E₁ E₂ : Set (MaSpace a ha)) (f : MaSpace a ha → MaSpace a ha) :
    IsDaIsometry E₁ E₂ f ↔
      Set.MapsTo f E₁ E₂ ∧ ∀ x ∈ E₁, ∀ y ∈ E₁, dist (f x) (f y) = dist x y :=
  Iff.rfl

/-- $E_1$ is $d_a$-isometric to $E_2$ when there exists a surjective $d_a$-isometry
$f : E_1 \to E_2$. -/
def AreDaIsometric (E₁ E₂ : Set (MaSpace a ha)) : Prop :=
  ∃ f : MaSpace a ha → MaSpace a ha, IsDaIsometry E₁ E₂ f ∧ Set.SurjOn f E₁ E₂

/-- Unfolding lemma for `AreDaIsometric`. -/
theorem areDaIsometric_iff (E₁ E₂ : Set (MaSpace a ha)) :
    AreDaIsometric E₁ E₂ ↔
      ∃ f : MaSpace a ha → MaSpace a ha, IsDaIsometry E₁ E₂ f ∧ Set.SurjOn f E₁ E₂ :=
  Iff.rfl

/-- A surjective distance-preserving map preserves boundedness of subsets. -/
theorem isBounded_of_surjOn_isDaIsometryOn {E₁ E₂ : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hE₁ : Bornology.IsBounded E₁)
    (hf : IsDaIsometryOn E₁ f) (hsurj : Set.SurjOn f E₁ E₂) : Bornology.IsBounded E₂ := by
  rw [Metric.isBounded_iff] at hE₁ ⊢
  obtain ⟨C, hC⟩ := hE₁
  refine ⟨C, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hsurj hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := hsurj hy₂
  rw [hf x₁ hx₁ x₂ hx₂]
  exact hC hx₁ hx₂

/-- Translation $T_c(x) = x + c$ on $M_a$. -/
def translation (c : MaSpace a ha) (x : MaSpace a ha) : MaSpace a ha :=
  x + c

/-- Evaluation of `translation c`. -/
@[simp, grind =]
theorem translation_apply (c x : MaSpace a ha) : translation c x = x + c :=
  rfl

/-- Translation is an isometry of `MaSpace a ha`. -/
theorem isometry_translation (c : MaSpace a ha) :
    Isometry (translation c : MaSpace a ha → MaSpace a ha) := by
  intro x y
  simp [translation, edist_dist, dist_eq_norm]

/-- Cancellation of opposite translations: `T_{-c} ∘ T_c = id`. -/
theorem translation_neg_apply (c x : MaSpace a ha) :
    translation (-c) (translation c x) = x := by
  simp [translation]

/-- Inner-product preservation for `T_{-q} ∘ f ∘ T_p` on $E_1 - p$. -/
theorem inner_translatedMap_eq {E₁ E₂ : Set (MaSpace a ha)}
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f) {p : MaSpace a ha}
    (hp : p ∈ E₁) {x y : MaSpace a ha} (hx : x ∈ E₁) (hy : y ∈ E₁) :
    ⟪(translation (-f p) ∘ f ∘ translation p) (x - p),
      (translation (-f p) ∘ f ∘ translation p) (y - p)⟫_ℝ = ⟪x - p, y - p⟫_ℝ := by
  let s : Set (MaSpace a ha) := {u | u + p ∈ E₁}
  let g : MaSpace a ha → MaSpace a ha := translation (-f p) ∘ f ∘ translation p
  have h0 : (0 : MaSpace a ha) ∈ s := by simpa [s] using hp
  have hg0 : g 0 = 0 := by simp [g, translation]
  have hg : ∀ u ∈ s, ∀ v ∈ s, dist (g u) (g v) = dist u v := by
    intro u hu v hv
    simp only [g, Function.comp_apply, translation_apply]
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (f (u + p) + -f p) - (f (v + p) + -f p) = f (u + p) - f (v + p) := by abel
    have hsub' : (u + p) - (v + p) = u - v := by abel
    rw [hsub, ← dist_eq_norm, hf.2 (u + p) hu (v + p) hv, dist_eq_norm, hsub']
  have hxs : x - p ∈ s := by simpa [s] using hx
  have hys : y - p ∈ s := by simpa [s] using hy
  exact TauCeti.real_inner_map_map_of_dist_map_eq h0 hg0 hg hxs hys

end Isometries

/-! ### Section 3: First-order generalized linear span $\mathrm{GS}(E, p)$ and index sets -/

section GenSpanAndIndex

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-- Witness predicate stating that `v` is the joint partial-sum limit of an $(m+1)$-row
infinite linear combination $\sum_{i=0}^{m} \sum_{j=0}^\infty \alpha_{ij}(x_{ij} - p)$ with
all $x_{ij} \in E$. -/
def IsGenSpanRep (E : Set (MaSpace a ha)) (p : MaSpace a ha) (m : ℕ)
    (xRep : Fin (m + 1) → ℕ → MaSpace a ha) (α : Fin (m + 1) → ℕ → ℝ)
    (v : MaSpace a ha) : Prop :=
  (∀ i j, xRep i j ∈ E) ∧
    Tendsto (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p))
      atTop (nhds v)

/-- Scaling a representation in `IsGenSpanRep`. -/
theorem IsGenSpanRep.smul {E : Set (MaSpace a ha)} {p : MaSpace a ha} {m : ℕ}
    {xRep : Fin (m + 1) → ℕ → MaSpace a ha} {α : Fin (m + 1) → ℕ → ℝ} {v : MaSpace a ha}
    (h : IsGenSpanRep E p m xRep α v) (c : ℝ) :
    IsGenSpanRep E p m xRep (fun i j ↦ c * α i j) (c • v) := by
  refine ⟨h.1, ?_⟩
  have hterm :
      (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, (c * α i j) • (xRep i j - p)) =
        fun N : ℕ ↦ c • ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p) := by
    ext N
    simp only [Finset.smul_sum, mul_smul]
  rw [hterm]
  exact h.2.const_smul c

/-- Combining two representations in `IsGenSpanRep` for addition. -/
theorem IsGenSpanRep.add {E : Set (MaSpace a ha)} {p : MaSpace a ha} {m₁ m₂ : ℕ}
    {x₁ : Fin (m₁ + 1) → ℕ → MaSpace a ha} {α₁ : Fin (m₁ + 1) → ℕ → ℝ} {v₁ : MaSpace a ha}
    {x₂ : Fin (m₂ + 1) → ℕ → MaSpace a ha} {α₂ : Fin (m₂ + 1) → ℕ → ℝ} {v₂ : MaSpace a ha}
    (h₁ : IsGenSpanRep E p m₁ x₁ α₁ v₁) (h₂ : IsGenSpanRep E p m₂ x₂ α₂ v₂) :
    IsGenSpanRep E p (m₁ + 1 + m₂)
      (Sum.elim x₁ x₂ ∘ (finSumFinEquiv.trans (finCongr (by omega))).symm)
      (Sum.elim α₁ α₂ ∘ (finSumFinEquiv.trans (finCongr (by omega))).symm)
      (v₁ + v₂) := by
  let e : Fin (m₁ + 1) ⊕ Fin (m₂ + 1) ≃ Fin (m₁ + 1 + m₂ + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨?_, ?_⟩
  · intro i j
    rcases hs : e.symm i with i₁ | i₂
    · simp only [Function.comp_apply, e, hs, Sum.elim_inl]
      exact h₁.1 i₁ j
    · simp only [Function.comp_apply, e, hs, Sum.elim_inr]
      exact h₂.1 i₂ j
  · have hterm :
        (fun N : ℕ ↦ ∑ i : Fin (m₁ + 1 + m₂ + 1), ∑ j ∈ Finset.range N,
          ((Sum.elim α₁ α₂ ∘ e.symm) i j) • (((Sum.elim x₁ x₂ ∘ e.symm) i j) - p)) =
        fun N : ℕ ↦
          (∑ i : Fin (m₁ + 1), ∑ j ∈ Finset.range N, α₁ i j • (x₁ i j - p)) +
          (∑ i : Fin (m₂ + 1), ∑ j ∈ Finset.range N, α₂ i j • (x₂ i j - p)) := by
      funext N
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp e.symm (fun k ↦ ∑ j ∈ Finset.range N,
        Sum.elim α₁ α₂ k j • (Sum.elim x₁ x₂ k j - p))]
      rw [Fintype.sum_sum_type]
      simp
    rw [hterm]
    exact h₁.2.add h₂.2

/-- The first-order generalized linear span $\mathrm{GS}(E, p)$ of $E \subseteq M_a$ with
respect to $p \in E$. -/
def genSpan (E : Set (MaSpace a ha)) (p : MaSpace a ha) : Set (MaSpace a ha) :=
  {u | ∃ m xRep α, IsGenSpanRep E p m xRep α (u - p)}

/-- Membership characterization for `genSpan`. -/
@[simp]
theorem mem_genSpan_iff (E : Set (MaSpace a ha)) (p u : MaSpace a ha) :
    u ∈ genSpan E p ↔ ∃ m xRep α, IsGenSpanRep E p m xRep α (u - p) :=
  Iff.rfl

/-- Every element of `E` lies in `genSpan E p` when `p ∈ E`. -/
theorem subset_genSpan {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    E ⊆ genSpan E p := by
  intro x hx
  refine ⟨0, fun _ j ↦ if j = 0 then x else p, fun _ j ↦ if j = 0 then 1 else 0, ?_, ?_⟩
  · intro _ j
    dsimp only
    split_ifs
    · exact hx
    · exact hp
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
    have hsplit : Finset.range N = insert 0 ((Finset.range N).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr hN)).symm
    rw [Fin.sum_univ_one]
    dsimp only
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have hrest : ∑ j ∈ (Finset.range N).erase 0,
        ((if j = 0 then (1 : ℝ) else 0) • ((if j = 0 then x else p) - p)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      simp [hj0]
    rw [hrest, add_zero]
    simp

/-- Base point membership `p ∈ genSpan E p` whenever `p ∈ E`. -/
theorem mem_genSpan_self {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    p ∈ genSpan E p :=
  subset_genSpan hp hp

/-- Monotonicity of `genSpan` in the generating set `E`. -/
theorem genSpan_mono {E₁ E₂ : Set (MaSpace a ha)} (hsub : E₁ ⊆ E₂) (p : MaSpace a ha) :
    genSpan E₁ p ⊆ genSpan E₂ p := by
  rintro u ⟨m, xRep, α, hx, ht⟩
  exact ⟨m, xRep, α, fun i j ↦ hsub (hx i j), ht⟩

/-- Zero-shifted first-order generalized linear span `genSpan E p - p` as a real `Submodule`. -/
def genSpanSubmodule (E : Set (MaSpace a ha)) (p : MaSpace a ha) (hp : p ∈ E) :
    Submodule ℝ (MaSpace a ha) where
  carrier := {v | p + v ∈ genSpan E p}
  zero_mem' := by simpa using mem_genSpan_self hp
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    simp only [Set.mem_ofPred_eq, mem_genSpan_iff, add_sub_cancel_left] at hv₁ hv₂ ⊢
    rcases hv₁ with ⟨m₁, x₁, α₁, h₁⟩
    rcases hv₂ with ⟨m₂, x₂, α₂, h₂⟩
    exact ⟨m₁ + 1 + m₂, _, _, h₁.add h₂⟩
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq, mem_genSpan_iff, add_sub_cancel_left] at hv ⊢
    rcases hv with ⟨m, xRep, α, h⟩
    exact ⟨m, xRep, fun i j ↦ c * α i j, h.smul c⟩

/-- Membership characterization for `genSpanSubmodule`. -/
@[simp, grind =]
theorem mem_genSpanSubmodule_iff {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    (v : MaSpace a ha) :
    v ∈ genSpanSubmodule E p hp ↔ p + v ∈ genSpan E p :=
  Iff.rfl

/-- Equivalently, `u ∈ genSpan E p` iff `u - p ∈ genSpanSubmodule E p hp`. -/
theorem mem_genSpan_iff_sub_mem {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    (u : MaSpace a ha) :
    u ∈ genSpan E p ↔ u - p ∈ genSpanSubmodule E p hp := by
  simp [mem_genSpanSubmodule_iff]

/-- Shifted by any `p' ∈ E`, `genSpan E p - p'` is still a real vector subspace of `MaSpace a ha`.
-/
def genSpanShiftSubmodule (E : Set (MaSpace a ha)) (p p' : MaSpace a ha) (hp : p ∈ E)
    (hp' : p' ∈ E) : Submodule ℝ (MaSpace a ha) where
  carrier := {v | p' + v ∈ genSpan E p}
  zero_mem' := by simpa using subset_genSpan hp hp'
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
    rw [mem_genSpan_iff_sub_mem hp] at hv₁ hv₂ ⊢
    have hp'_sub : p' - p ∈ genSpanSubmodule E p hp :=
      (mem_genSpan_iff_sub_mem hp p').mp (subset_genSpan hp hp')
    have hEq : (p' + (v₁ + v₂)) - p = ((p' + v₁) - p) + ((p' + v₂) - p) - (p' - p) := by abel
    rw [hEq]
    exact (genSpanSubmodule E p hp).sub_mem
      ((genSpanSubmodule E p hp).add_mem hv₁ hv₂) hp'_sub
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [mem_genSpan_iff_sub_mem hp] at hv ⊢
    have hp'_sub : p' - p ∈ genSpanSubmodule E p hp :=
      (mem_genSpan_iff_sub_mem hp p').mp (subset_genSpan hp hp')
    have hEq : (p' + c • v) - p = c • ((p' + v) - p) + (1 - c) • (p' - p) := by
      simp only [sub_smul, one_smul, smul_sub, smul_add]
      abel
    rw [hEq]
    exact (genSpanSubmodule E p hp).add_mem
      ((genSpanSubmodule E p hp).smul_mem c hv) ((genSpanSubmodule E p hp).smul_mem (1 - c) hp'_sub)

/-- If $E = \{p\}$, then $\mathrm{GS}(E, p) = \{p\}$. -/
theorem genSpan_singleton (p : MaSpace a ha) : genSpan ({p} : Set (MaSpace a ha)) p = {p} := by
  ext u
  constructor
  · rintro ⟨m, xRep, α, hx, ht⟩
    have h0 : (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - p)) =
        fun _ ↦ (0 : MaSpace a ha) := by
      funext N
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hxp : xRep i j = p := hx i j
      simp [hxp]
    rw [h0] at ht
    have hsub : u - p = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    exact sub_eq_zero.mp hsub
  · intro hu
    subst hu
    exact mem_genSpan_self rfl

/-- The index set $\Lambda(E)$ of $E \subseteq M_a$. -/
def indexSet (E : Set (MaSpace a ha)) : Set ℕ :=
  {i | ∃ x ∈ E, ∃ α : ℝ, α ≠ 0 ∧ x + α • basisVec a ha i ∈ E}

/-- Membership characterization for `indexSet`. -/
@[simp, grind =]
theorem mem_indexSet_iff (E : Set (MaSpace a ha)) (i : ℕ) :
    i ∈ indexSet E ↔ ∃ x ∈ E, ∃ α : ℝ, α ≠ 0 ∧ x + α • basisVec a ha i ∈ E :=
  Iff.rfl

/-- A subset $E \subseteq M_a$ is degenerate if $\Lambda(E) \ne \mathbb{N}$. -/
def IsDegenerate (E : Set (MaSpace a ha)) : Prop :=
  indexSet E ≠ Set.univ

/-- A subset $E \subseteq M_a$ is non-degenerate if $\Lambda(E) = \mathbb{N}$. -/
def IsNonDegenerate (E : Set (MaSpace a ha)) : Prop :=
  indexSet E = Set.univ

/-- A set with a nonempty index set has at least two elements. -/
theorem nontrivial_of_indexSet_nonempty {E : Set (MaSpace a ha)} (h : (indexSet E).Nonempty) :
    E.Nontrivial := by
  obtain ⟨i, x, hx, α, hα, hx'⟩ := h
  refine ⟨x, hx, x + α • basisVec a ha i, hx', ?_⟩
  intro heq
  have hcoord := congrArg (fun z : MaSpace a ha ↦ z i) heq
  simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true, smul_eq_mul,
    mul_one] at hcoord
  have : α = 0 := by linarith
  exact hα this

/-- Monotonicity of `indexSet` under set inclusion. -/
theorem indexSet_mono {E₁ E₂ : Set (MaSpace a ha)} (h : E₁ ⊆ E₂) : indexSet E₁ ⊆ indexSet E₂ := by
  rintro i ⟨x, hx, α, hα, hx'⟩
  exact ⟨x, h hx, α, hα, h hx'⟩

/-- If $i \in \Lambda(E)$ and $p \in E$, then the full coordinate line $p + \alpha e_i$ lies in
$\mathrm{GS}(E, p)$ for all $\alpha \in \mathbb{R}$. -/
theorem add_smul_basisVec_mem_genSpan {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E)
    {i : ℕ} (hi : i ∈ indexSet E) (α : ℝ) :
    p + α • basisVec a ha i ∈ genSpan E p := by
  obtain ⟨x, hx, α₀, hα₀, hx'⟩ := hi
  have hx_mem : x - p ∈ genSpanSubmodule E p hp :=
    (mem_genSpan_iff_sub_mem hp x).mp (subset_genSpan hp hx)
  have hx'_mem : (x + α₀ • basisVec a ha i) - p ∈ genSpanSubmodule E p hp :=
    (mem_genSpan_iff_sub_mem hp (x + α₀ • basisVec a ha i)).mp (subset_genSpan hp hx')
  have hdiff : α • basisVec a ha i =
      (α / α₀) • ((x + α₀ • basisVec a ha i) - p - (x - p)) := by
    have h1 : (x + α₀ • basisVec a ha i) - p - (x - p) = α₀ • basisVec a ha i := by abel
    rw [h1, smul_smul, div_mul_cancel₀ _ hα₀]
  rw [← mem_genSpanSubmodule_iff hp, hdiff]
  exact (genSpanSubmodule E p hp).smul_mem (α / α₀)
    ((genSpanSubmodule E p hp).sub_mem hx'_mem hx_mem)

/-- Unconditional $(\Leftarrow)$ direction of coordinatewise index-set non-membership: if
$x_i = p_i$ for all $x \in \mathrm{GS}(E, p)$, then $i \notin \Lambda(E)$. -/
theorem notMem_indexSet_of_forall_coord_eq {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {i : ℕ} (hcoord : ∀ x ∈ genSpan E p, x i = p i) : i ∉ indexSet E := by
  rintro ⟨x, hx, α, hα, hx'⟩
  have h1 : x i = p i := hcoord x (subset_genSpan hp hx)
  have h2 : (x + α • basisVec a ha i) i = p i := hcoord _ (subset_genSpan hp hx')
  simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true, smul_eq_mul,
    mul_one] at h2
  have : α = 0 := by linarith
  exact hα this

/-- Coordinate-product closure of a subset $E \subseteq M_a$: replacing the $i$-th coordinate
of any $x \in E$ by the $i$-th coordinate of any $y \in E$ remains in $E$. -/
def IsCoordProd (E : Set (MaSpace a ha)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ i : ℕ, x + (y i - x i) • basisVec a ha i ∈ E

/-- Unfolding lemma for `IsCoordProd`. -/
theorem isCoordProd_iff (E : Set (MaSpace a ha)) :
    IsCoordProd E ↔ ∀ x ∈ E, ∀ y ∈ E, ∀ i : ℕ, x + (y i - x i) • basisVec a ha i ∈ E :=
  Iff.rfl

/-- Exact coordinatewise characterization of $i \notin \Lambda(E)$ under `IsCoordProd E`. -/
theorem notMem_indexSet_iff_forall_coord_eq_of_isCoordProd {E : Set (MaSpace a ha)}
    (hE : IsCoordProd E) {p : MaSpace a ha} (hp : p ∈ E) (i : ℕ) :
    i ∉ indexSet E ↔ ∀ x ∈ genSpan E p, x i = p i := by
  constructor
  · intro hi u hu
    have hE_coord : ∀ x ∈ E, x i = p i := by
      intro x hx
      by_contra hne
      have hdiff : x i - p i ≠ 0 := sub_ne_zero.mpr hne
      have hmem : p + (x i - p i) • basisVec a ha i ∈ E := hE p hp x hx i
      exact hi ⟨p, hp, x i - p i, hdiff, hmem⟩
    rcases hu with ⟨m, xRep, α, hxRep, ht⟩
    have hcont : Continuous (fun z : MaSpace a ha ↦ z i) :=
      (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) i).continuous
    have ht_coord := (hcont.tendsto (u - p)).comp ht
    have hzero : (fun N : ℕ ↦ (∑ k : Fin (m + 1), ∑ j ∈ Finset.range N,
        α k j • (xRep k j - p)) i) = fun _ ↦ 0 := by
      ext N
      simp only [WeightedLp.sum_apply, WeightedLp.smul_apply, WeightedLp.sub_apply]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hE_coord (xRep k j) (hxRep k j), sub_self, smul_zero]
    dsimp only [Function.comp_def] at ht_coord
    rw [hzero] at ht_coord
    have hsub : u i - p i = 0 := tendsto_nhds_unique ht_coord tendsto_const_nhds
    exact sub_eq_zero.mp hsub
  · exact notMem_indexSet_of_forall_coord_eq hp

end GenSpanAndIndex

end Papers.arxiv_2112_13563
