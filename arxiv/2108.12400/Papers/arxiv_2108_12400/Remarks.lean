module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, Francisco J.
   Carmona Fuertes, "On the concept of non-ultrametric non-Archimedean analysis",
   arXiv:2108.12400 (v1), https://arxiv.org/abs/2108.12400. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2108_12400.MainResult

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Concluding Remarks, Ultrametric Sphere-Shift Isometries, and Statement-Refinement Counterexamples

This module formalizes Section 3 (*Concluding remarks*) of Javier Cabello Sánchez and Francisco J.
Carmona Fuertes, *On the concept of non-ultrametric non-Archimedean analysis*
(`arXiv:2108.12400v1`), together with concrete counterexamples and `p`-adic benchmarks backing the
statement refinements in `README.md#formalization-notes`, under standard Lean axioms.

In Section 3, the authors contrast three regimes of isometric rigidity and metric betweenness:

1. **Strict convexity versus non-Archimedean `ℓ^1` betweenness and optimization**:
   In any real strictly convex normed space `E`, equality `‖c - a‖ = ‖c - b‖ + ‖b - a‖` holds if
   and only if `b ∈ segment ℝ a c`, and the distance pair `(‖c - b‖, ‖b - a‖)` uniquely determines
   `b`. Over an ultrametric normed field `K`, equality `‖c - a‖₁ = ‖c - b‖₁ + ‖b - a‖₁` on
   `PlaneL1 K` (`WithLp 1 (K × K)`) holds if and only if each coordinate of `b` agrees with the
   corresponding coordinate of `a` or `c` (reducing for `b ∉ {a, c}` to sharing one coordinate with
   `a` and the other with `c`); when `‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖`, the distance pair
   `(‖c - b‖₁, ‖b - a‖₁)` uniquely determines `b`, and `‖c - a‖₁ = ‖c - b‖₁ + ‖b - a‖₁`
   characterizes the global minimizers of `x ↦ ‖c - x‖₁ + ‖x - a‖₁`.
2. **Kubzdela's sphere-shift isometries on ultrametric normed spaces**:
   On any ultrametric seminormed group `E` with `‖e₀‖ < ‖v₀‖`, shifting the sphere
   `{v : E | ‖v‖ = ‖v₀‖}` by `e₀` while fixing its complement defines a centred bijective isometry
   `E ≃ᵢ E`. On `(ℚ_[p]^2, ‖·‖_∞)`, this yields a centred bijective isometry mapping `(1, 0)` to
   `(1, p)`, breaking coordinate-axis preservation.
3. **Axial isometries for norms absolute with respect to a basis, and real versus complex
   Mazur–Ulam behavior**:
   Every space carrying a norm absolute with respect to a basis admits all translated
   coordinatewise scalar isometries `x ↦ v₀ + ∑ i, τ_i (b.repr x i) • b_i`. Over `ℝ`, every
   isometry `ℝ ≃ᵢ ℝ` (and between real normed spaces) is affine by the Mazur–Ulam theorem, whereas
   complex conjugation `Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ` is a centred `ℝ`-linear isometry on `ℂ` that
   is not `ℂ`-linear, and `1`-dimensional sphere shifts on `ℚ_[p]` lift via
   `planeL1DirectIsometry` and `spaceL1MonomialIsometry` to centred bijective isometries of
   `(ℚ_[p]^2, ‖·‖_1)` and `(ℚ_[p]^n, ‖·‖_1)` that are neither additive nor `ℚ_[p]`-homogeneous.

## Main declarations

* `Papers.arxiv_2108_12400.norm_sub_eq_add_iff_mem_segment_of_strictConvex`,
  `Papers.arxiv_2108_12400.eq_combo_of_norm_sub_eq_add_of_strictConvex`,
  `Papers.arxiv_2108_12400.eq_of_norm_sub_eq_add_of_dist_pair_of_strictConvex`: metric
  betweenness characterization and unique determination by distances in real strictly convex normed
  spaces.
* `Papers.arxiv_2108_12400.planeL1_betweenness_iff`,
  `Papers.arxiv_2108_12400.planeL1_betweenness_iff_of_ne`,
  `Papers.arxiv_2108_12400.planeL1_eq_of_norm_sub_eq_add_of_norm_coord_ne`,
  `Papers.arxiv_2108_12400.planeL1_padic_not_unique_of_norm_coord_eq`,
  `Papers.arxiv_2108_12400.planeL1_isMinOn_norm_sub_add_iff`,
  `Papers.arxiv_2108_12400.planeL1_setOf_minimizer_eq_four`: non-Archimedean `PlaneL1 K` metric
  betweenness, unique determination when `‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖`, sharpness on
  `ℚ_[p]^2` when `‖a.fst - c.fst‖ = ‖a.snd - c.snd‖`, and global-minimum characterization of
  `x ↦ ‖c - x‖₁ + ‖x - a‖₁`.
* `Papers.arxiv_2108_12400.ultrametricSphereShift`,
  `Papers.arxiv_2108_12400.isometry_ultrametricSphereShift`,
  `Papers.arxiv_2108_12400.ultrametricSphereShiftEquiv`,
  `Papers.arxiv_2108_12400.isCentredIsometry_ultrametricSphereShiftEquiv`,
  `Papers.arxiv_2108_12400.padic_spaceLInfty_sphereShift_breaks_axes`: Kubzdela's sphere-shift
  isometry on ultrametric normed groups and concrete `(ℚ_[p]^2, ‖·‖_∞)` axis-breaking witness.
* `Papers.arxiv_2108_12400.axialIsometryOfAbsoluteBasis`,
  `Papers.arxiv_2108_12400.piLp_axialIsometry`,
  `Papers.arxiv_2108_12400.real_isometryEquiv_eq_add_or_neg_add`,
  `Papers.arxiv_2108_12400.real_banach_isometryEquiv_isAffine`,
  `Papers.arxiv_2108_12400.complex_conjLIE_not_complexLinear`: axial bijective isometries for
  arbitrary norms absolute with respect to a basis, affine rigidity of real isometries, and
  non-`ℂ`-linearity of complex conjugation on `ℂ`.
* `Papers.arxiv_2108_12400.planeL1CoordSwap_padic_not_arbitrary_axial`,
  `Papers.arxiv_2108_12400.planeL1_rat_betweenness_counterexample`,
  `Papers.arxiv_2108_12400.planeL1_rat_unique_determination_counterexample`,
  `Papers.arxiv_2108_12400.padic_planeL1_nonUltrametric_nonLinear_centred_isometry`,
  `Papers.arxiv_2108_12400.padic_spaceL1_nonUltrametric_nonLinear_centred_isometry`: concrete
  counterexamples and `p`-adic intended-domain benchmarks.

## Source correspondence

* `NonUltraNonArchi.tex` (`arXiv:2108.12400v1`):
  * Section 3, Remark 3.1 (lines 480–499):
    * Real strictly convex analogy (lines 481–485):
      `norm_sub_eq_add_iff_mem_segment_of_strictConvex`,
      `norm_sub_smul_eq_of_norm_sub_eq_add_of_strictConvex`,
      `eq_combo_of_norm_sub_eq_add_of_strictConvex`,
      `eq_of_norm_sub_eq_add_of_strictConvex`,
      `eq_of_norm_sub_eq_add_of_dist_pair_of_strictConvex`.
    * Non-Archimedean `(K^2, ‖·‖_1)` betweenness & unique determination (lines 487–489):
      `ultrametric_norm_add_eq_add_iff`, `ultrametric_norm_sub_eq_add_iff`,
      `planeL1_betweenness_iff`, `planeL1_betweenness_iff_mem_four`,
      `planeL1_betweenness_iff_of_ne`,
      `planeL1_eq_of_norm_sub_eq_add_of_norm_coord_ne`,
      `planeL1_eq_of_norm_sub_eq_add_of_dist_pair_eq`,
      `planeL1_padic_not_unique_of_norm_coord_eq`.
    * Optimization minimum of `x ↦ ‖c - x‖₁ + ‖x - a‖₁` (lines 490–492):
      `planeL1_norm_sub_le_norm_sub_add_norm_sub`,
      `planeL1_forall_le_norm_sub_add_iff`,
      `planeL1_isMinOn_norm_sub_add_iff`,
      `planeL1_setOf_minimizer_eq_four`,
      `planeL1_setOf_ne_endpoints_minimizer_eq_two`,
      `planeL1_unique_minimizer_iff`.
  * Section 3, Remark 3.2 (lines 501–509):
    `ultrametricSphereShift`, `norm_ultrametricSphereShift`, `ultrametricSphereShift_neg_comp`,
    `isometry_ultrametricSphereShift`, `ultrametricSphereShiftEquiv`,
    `isCentredIsometry_ultrametricSphereShiftEquiv`, `padic_spaceLInfty_sphereShift_breaks_axes`.
  * Section 3, Remark 3.3 (lines 511–521):
    `axialIsometryOfAbsoluteBasis`, `isCentredIsometry_axialIsometryOfAbsoluteBasis_zero_iff`,
    `piLp_axialIsometry`, `real_isometryEquiv_eq_add_or_neg_add`,
    `real_banach_isometryEquiv_isAffine`, `complex_conjLIE_not_complexLinear`.

## Formalization Notes

Four statement refinements documented in `README.md#formalization-notes` for
`arXiv:2108.12400v1` are backed by concrete counterexamples on canonical carriers across
`MainResult.lean` and this module:

1. **Proposition 2.3 (``, lines 299–307)**: the displayed formula
   `\psi(a, b) = (\alpha, \beta) + (\tau_2(a), \tau_1(b))` swaps the scalar maps `\tau_1, \tau_2`
   rather than the input coordinates `a, b` (unlike the proof on lines 343–346, which composes with
   `(a, b) \mapsto (b, a)`). `planeL1CoordSwap_padic_not_arbitrary_axial` (specializing
   `planeL1CoordSwap_not_eq_unswapped` and `planeL1CoordSwap_not_eq_unswapped_padic`) proves that
   for every prime `p`, `planeL1CoordSwap ℚ_[p]` is a centred bijective isometry that cannot be
   written as `c + (f(a), g(b))` for any `c` and `f, g : ℚ_[p] → ℚ_[p]`.
2. **Theorem 2.5 (``, lines 387–396)**: for
   `\phi(a_1, \dots, a_n) = (\tau_1(a_{\sigma(1)}), \dots, \tau_n(a_{\sigma(n)}))` to be a
   *centred* isometry (`\phi(0) = 0`), each scalar isometry `\tau_i` must satisfy `\tau_i(0) = 0`
   (`isCentredIsometry_spaceL1MonomialIsometry_iff` and
   `not_isCentredIsometry_spaceL1MonomialIsometry_addRight_padic` in `MainResult.lean`; see also
   `isCentredIsometry_piLp_axialIsometry_zero_iff` here).
3. **Omitted ultrametricity hypothesis on `\K` in Section 2 and Remark 3.1**: Section 2 (line 269)
   states only that `\K` is a valued field (`Definition 1.1`), whereas the proofs in Section 2
   (lines 291, 378) invoke the ultrametric inequality on `\val`. Over `(ℚ, |·|)` and `(ℝ, |·|)`,
   `planeL1_rat_betweenness_counterexample`, `planeL1_real_betweenness_counterexample`,
   `planeL1_rat_unique_determination_counterexample`, and
   `planeL1_real_unique_determination_counterexample` show that both coordinate-sharing betweenness
   and unique determination under `|a_1 - c_1| ≠ |a_2 - c_2|` fail without `[IsUltrametricDist K]`.
4. **Endpoint solutions in Remark 3.1 (lines 487–491)**: without Lemma 2.2's distinctness condition
   `b ∉ {a, c}`, the endpoints `b = a` and `b = c` also satisfy `‖c - a‖₁ = ‖c - b‖₁ + ‖b - a‖₁`
   and also attain the global minimum of `x ↦ ‖c - x‖₁ + ‖x - a‖₁`
   (`planeL1_padic_endpoint_betweenness_and_four_minimizers`). Unique determination by
   `(‖c - b‖₁, ‖b - a‖₁)` under `‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖`, however, holds for all four
   minimizers (`planeL1_eq_of_norm_sub_eq_add_of_norm_coord_ne`).
-/

public section

open scoped ENNReal NNReal Convex

namespace Papers.arxiv_2108_12400

/-! ### Strict convexity versus non-Archimedean `ℓ^1` metric betweenness and optimization -/

/-- In a real strictly convex normed space `E`, three points `a, b, c : E` satisfy the metric
betweenness identity `‖c - a‖ = ‖c - b‖ + ‖b - a‖` if and only if `b` belongs to the closed segment
`segment ℝ a c`. -/
theorem norm_sub_eq_add_iff_mem_segment_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] (a b c : E) :
    ‖c - a‖ = ‖c - b‖ + ‖b - a‖ ↔ b ∈ segment ℝ a c := by
  rw [mem_segment_iff_sameRay, SameRay.sameRay_comm, sameRay_iff_norm_add, sub_add_sub_cancel]

/-- In a real strictly convex normed space `E`, equality `‖c - a‖ = ‖c - b‖ + ‖b - a‖` forces the
scaled affine relation `‖c - a‖ • b = ‖c - b‖ • a + ‖b - a‖ • c`. -/
theorem norm_sub_smul_eq_of_norm_sub_eq_add_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {a b c : E}
    (h : ‖c - a‖ = ‖c - b‖ + ‖b - a‖) :
    ‖c - a‖ • b = ‖c - b‖ • a + ‖b - a‖ • c := by
  have hray : SameRay ℝ (c - b) (b - a) := by
    rw [sameRay_iff_norm_add, sub_add_sub_cancel]
    exact h
  have hsmul : ‖c - b‖ • (b - a) = ‖b - a‖ • (c - b) := hray.norm_smul_eq
  have hca_cb : ‖c - a‖ • (c - b) = ‖c - b‖ • (c - a) := by
    calc
      ‖c - a‖ • (c - b) = (‖c - b‖ + ‖b - a‖) • (c - b) := by rw [h]
      _ = ‖c - b‖ • (c - b) + ‖b - a‖ • (c - b) := add_smul _ _ _
      _ = ‖c - b‖ • (c - b) + ‖c - b‖ • (b - a) := by rw [← hsmul]
      _ = ‖c - b‖ • ((c - b) + (b - a)) := (smul_add _ _ _).symm
      _ = ‖c - b‖ • (c - a) := by rw [sub_add_sub_cancel]
  calc
    ‖c - a‖ • b = ‖c - a‖ • c - ‖c - a‖ • (c - b) := by
      rw [← smul_sub, sub_sub_cancel]
    _ = (‖c - b‖ + ‖b - a‖) • c - ‖c - b‖ • (c - a) := by rw [hca_cb, h]
    _ = ‖c - b‖ • a + ‖b - a‖ • c := by
      rw [add_smul, smul_sub]
      abel

/-- Explicit convex-combination formula for `b` in terms of the distances `‖c - b‖` and `‖b - a‖`
when `c ≠ a` in a real strictly convex normed space. -/
theorem eq_combo_of_norm_sub_eq_add_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {a b c : E} (hca : c ≠ a)
    (h : ‖c - a‖ = ‖c - b‖ + ‖b - a‖) :
    b = (‖c - b‖ / ‖c - a‖) • a + (‖b - a‖ / ‖c - a‖) • c := by
  have hnorm : ‖c - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hca)
  have hsmul := congrArg ((‖c - a‖)⁻¹ • ·) (norm_sub_smul_eq_of_norm_sub_eq_add_of_strictConvex h)
  simpa [smul_add, smul_smul, inv_mul_cancel₀ hnorm, div_eq_inv_mul] using hsmul

/-- In a real strictly convex normed space `E`, a point `b` satisfying `‖c - a‖ = ‖c - b‖ + ‖b - a‖`
is uniquely determined by the pair of distances `(‖c - b‖, ‖b - a‖)`. -/
theorem eq_of_norm_sub_eq_add_of_dist_pair_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {a b₁ b₂ c : E}
    (hb₁ : ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖) (hb₂ : ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖)
    (hcb : ‖c - b₁‖ = ‖c - b₂‖) (hba : ‖b₁ - a‖ = ‖b₂ - a‖) :
    b₁ = b₂ := by
  rcases eq_or_ne c a with rfl | hca
  · have h0 : ‖c - b₁‖ + ‖b₁ - c‖ = 0 := by simpa using hb₁.symm
    have hcb₁ : ‖c - b₁‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (b₁ - c)]) (norm_nonneg (c - b₁))
    have hcb₂ : ‖c - b₂‖ = 0 := hcb ▸ hcb₁
    have hc₁ : c = b₁ := sub_eq_zero.mp (norm_eq_zero.mp hcb₁)
    have hc₂ : c = b₂ := sub_eq_zero.mp (norm_eq_zero.mp hcb₂)
    exact hc₁.symm.trans hc₂
  · rw [eq_combo_of_norm_sub_eq_add_of_strictConvex hca hb₁,
      eq_combo_of_norm_sub_eq_add_of_strictConvex hca hb₂, hcb, hba]

/-- Strengthened uniqueness in a real strictly convex normed space: among points `b` satisfying
`‖c - a‖ = ‖c - b‖ + ‖b - a‖`, the single distance `‖c - b‖` already determines `b`. -/
theorem eq_of_norm_sub_eq_add_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {a b₁ b₂ c : E}
    (hb₁ : ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖) (hb₂ : ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖)
    (hcb : ‖c - b₁‖ = ‖c - b₂‖) :
    b₁ = b₂ :=
  eq_of_norm_sub_eq_add_of_dist_pair_of_strictConvex hb₁ hb₂ hcb (by linarith)

/-- In an ultrametric normed additive commutative group, equality in the subadditive triangle
inequality `‖u + v‖ = ‖u‖ + ‖v‖` holds if and only if `u = 0` or `v = 0`. -/
theorem ultrametric_norm_add_eq_add_iff {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (u v : E) :
    ‖u + v‖ = ‖u‖ + ‖v‖ ↔ u = 0 ∨ v = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmax : ‖u‖ + ‖v‖ ≤ max ‖u‖ ‖v‖ := h ▸ IsUltrametricDist.norm_add_le_max u v
    rcases le_total ‖u‖ ‖v‖ with huv | hvu
    · rw [max_eq_right huv] at hmax
      exact Or.inl (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg u)))
    · rw [max_eq_left hvu] at hmax
      exact Or.inr (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v)))
  · rintro (rfl | rfl) <;> simp

/-- In an ultrametric normed additive commutative group, three points `a, b, c` satisfy
`‖c - a‖ = ‖c - b‖ + ‖b - a‖` if and only if `b = a` or `b = c`. -/
theorem ultrametric_norm_sub_eq_add_iff {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (a b c : E) :
    ‖c - a‖ = ‖c - b‖ + ‖b - a‖ ↔ b = a ∨ b = c := by
  rw [← sub_add_sub_cancel c b a, ultrametric_norm_add_eq_add_iff, sub_eq_zero, sub_eq_zero,
    or_comm, eq_comm (a := c)]

private theorem norm_sub_triangle {E : Type*} [SeminormedAddCommGroup E] (c b a : E) :
    ‖c - a‖ ≤ ‖c - b‖ + ‖b - a‖ := by
  simpa only [dist_eq_norm] using dist_triangle c b a

/-- Over an ultrametric normed field `K`, three points `a, b, c` in `WithLp 1 (K × K)` satisfy
`‖c - a‖ = ‖c - b‖ + ‖b - a‖` if and only if each coordinate of `b` coincides with the
corresponding coordinate of `a` or `c`. -/
theorem planeL1_betweenness_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a b c : WithLp 1 (K × K)) :
    ‖c - a‖ = ‖c - b‖ + ‖b - a‖ ↔
      (b.fst = a.fst ∨ b.fst = c.fst) ∧ (b.snd = a.snd ∨ b.snd = c.snd) := by
  rw [norm_planeL1_eq_add, norm_planeL1_eq_add, norm_planeL1_eq_add]
  change ‖c.fst - a.fst‖ + ‖c.snd - a.snd‖ =
      (‖c.fst - b.fst‖ + ‖c.snd - b.snd‖) + (‖b.fst - a.fst‖ + ‖b.snd - a.snd‖) ↔ _
  rw [← ultrametric_norm_sub_eq_add_iff a.fst b.fst c.fst,
    ← ultrametric_norm_sub_eq_add_iff a.snd b.snd c.snd]
  have h1 : ‖c.fst - a.fst‖ ≤ ‖c.fst - b.fst‖ + ‖b.fst - a.fst‖ :=
    norm_sub_triangle c.fst b.fst a.fst
  have h2 : ‖c.snd - a.snd‖ ≤ ‖c.snd - b.snd‖ + ‖b.snd - a.snd‖ :=
    norm_sub_triangle c.snd b.snd a.snd
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨e1, e2⟩
    linarith

/-- Explicit four-point set characterization of `‖c - a‖ = ‖c - b‖ + ‖b - a‖` in
`WithLp 1 (K × K)` over an ultrametric normed field `K`. -/
theorem planeL1_betweenness_iff_mem_four {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a b c : WithLp 1 (K × K)) :
    ‖c - a‖ = ‖c - b‖ + ‖b - a‖ ↔
      b ∈ ({a, c, WithLp.toLp 1 (a.fst, c.snd), WithLp.toLp 1 (c.fst, a.snd)} :
        Set (WithLp 1 (K × K))) := by
  rw [planeL1_betweenness_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (WithLp.ofLp_injective 1 (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inl (WithLp.ofLp_injective 1 (Prod.ext h1 h2))))
    · exact Or.inr (Or.inr (Or.inr (WithLp.ofLp_injective 1 (Prod.ext h1 h2))))
    · exact Or.inr (Or.inl (WithLp.ofLp_injective 1 (Prod.ext h1 h2)))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Over an ultrametric normed field `K`, for `b` distinct from both endpoints `a` and `c` in
`WithLp 1 (K × K)`, equality `‖c - a‖ = ‖c - b‖ + ‖b - a‖` holds if and only if `b` shares one
coordinate with `a` and the other coordinate with `c`. -/
theorem planeL1_betweenness_iff_of_ne {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b c : WithLp 1 (K × K)} (hba : b ≠ a) (hbc : b ≠ c) :
    ‖c - a‖ = ‖c - b‖ + ‖b - a‖ ↔
      (b.fst = a.fst ∧ b.snd = c.snd) ∨ (b.fst = c.fst ∧ b.snd = a.snd) := by
  rw [planeL1_betweenness_iff]
  have hba' : ¬ (b.fst = a.fst ∧ b.snd = a.snd) := by
    rintro ⟨hf, hs⟩
    exact hba (WithLp.ofLp_injective 1 (Prod.ext hf hs))
  have hbc' : ¬ (b.fst = c.fst ∧ b.snd = c.snd) := by
    rintro ⟨hf, hs⟩
    exact hbc (WithLp.ofLp_injective 1 (Prod.ext hf hs))
  tauto

/-- Over an ultrametric normed field `K`, if `‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖`, then any point
`b : WithLp 1 (K × K)` satisfying `‖c - a‖ = ‖c - b‖ + ‖b - a‖` is uniquely determined by its
distance `‖c - b‖` (even including the endpoint cases `b = a` and `b = c`). -/
theorem planeL1_eq_of_norm_sub_eq_add_of_norm_coord_ne {K : Type*} [NormedField K]
    [IsUltrametricDist K] {a b₁ b₂ c : WithLp 1 (K × K)}
    (hne : ‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖)
    (hb₁ : ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖)
    (hb₂ : ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖)
    (hcb : ‖c - b₁‖ = ‖c - b₂‖) :
    b₁ = b₂ := by
  have hne' : ‖c.fst - a.fst‖ ≠ ‖c.snd - a.snd‖ := by
    rwa [norm_sub_rev c.fst a.fst, norm_sub_rev c.snd a.snd]
  obtain ⟨h1f | h1f, h1s | h1s⟩ := (planeL1_betweenness_iff a b₁ c).mp hb₁ <;>
    obtain ⟨h2f | h2f, h2s | h2s⟩ := (planeL1_betweenness_iff a b₂ c).mp hb₂
  all_goals
    rw [norm_planeL1_eq_add, norm_planeL1_eq_add] at hcb
    change ‖c.fst - b₁.fst‖ + ‖c.snd - b₁.snd‖ = ‖c.fst - b₂.fst‖ + ‖c.snd - b₂.snd‖ at hcb
    rw [h1f, h1s, h2f, h2s] at hcb
    simp only [sub_self, norm_zero, add_zero, zero_add] at hcb
  · exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans h2f.symm) (h1s.trans h2s.symm))
  · have h0 : ‖c.snd - a.snd‖ = 0 := by linarith
    have heq : c.snd = a.snd := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1
      (Prod.ext (h1f.trans h2f.symm) (h1s.trans (heq.symm.trans h2s.symm)))
  · have h0 : ‖c.fst - a.fst‖ = 0 := by linarith
    have heq : c.fst = a.fst := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1
      (Prod.ext (h1f.trans (heq.symm.trans h2f.symm)) (h1s.trans h2s.symm))
  · have h01 : ‖c.fst - a.fst‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (c.snd - a.snd)]) (norm_nonneg _)
    have h02 : ‖c.snd - a.snd‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (c.fst - a.fst)]) (norm_nonneg _)
    exact False.elim (hne' (h01.trans h02.symm))
  · have h0 : ‖c.snd - a.snd‖ = 0 := by linarith
    have heq : c.snd = a.snd := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans h2f.symm) (h1s.trans (heq.trans h2s.symm)))
  · exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans h2f.symm) (h1s.trans h2s.symm))
  · exact False.elim (hne' hcb)
  · have h0 : ‖c.fst - a.fst‖ = 0 := by linarith
    have heq : c.fst = a.fst := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1
      (Prod.ext (h1f.trans (heq.symm.trans h2f.symm)) (h1s.trans h2s.symm))
  · have h0 : ‖c.fst - a.fst‖ = 0 := by linarith
    have heq : c.fst = a.fst := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans (heq.trans h2f.symm)) (h1s.trans h2s.symm))
  · exact False.elim (hne' hcb.symm)
  · exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans h2f.symm) (h1s.trans h2s.symm))
  · have h0 : ‖c.snd - a.snd‖ = 0 := by linarith
    have heq : c.snd = a.snd := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1
      (Prod.ext (h1f.trans h2f.symm) (h1s.trans (heq.symm.trans h2s.symm)))
  · have h01 : ‖c.fst - a.fst‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (c.snd - a.snd)]) (norm_nonneg _)
    have h02 : ‖c.snd - a.snd‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (c.fst - a.fst)]) (norm_nonneg _)
    exact False.elim (hne' (h01.trans h02.symm))
  · have h0 : ‖c.fst - a.fst‖ = 0 := by linarith
    have heq : c.fst = a.fst := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans (heq.trans h2f.symm)) (h1s.trans h2s.symm))
  · have h0 : ‖c.snd - a.snd‖ = 0 := by linarith
    have heq : c.snd = a.snd := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans h2f.symm) (h1s.trans (heq.trans h2s.symm)))
  · exact WithLp.ofLp_injective 1 (Prod.ext (h1f.trans h2f.symm) (h1s.trans h2s.symm))

/-- Distance-pair formulation of `planeL1_eq_of_norm_sub_eq_add_of_norm_coord_ne`: when
`‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖`, any `b : WithLp 1 (K × K)` satisfying
`‖c - a‖ = ‖c - b‖ + ‖b - a‖` is uniquely determined by `(‖c - b‖, ‖b - a‖)`. -/
theorem planeL1_eq_of_norm_sub_eq_add_of_dist_pair_eq {K : Type*} [NormedField K]
    [IsUltrametricDist K] {a b₁ b₂ c : WithLp 1 (K × K)}
    (hne : ‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖)
    (hb₁ : ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖)
    (hb₂ : ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖)
    (hdist : (‖c - b₁‖, ‖b₁ - a‖) = (‖c - b₂‖, ‖b₂ - a‖)) :
    b₁ = b₂ :=
  planeL1_eq_of_norm_sub_eq_add_of_norm_coord_ne hne hb₁ hb₂ (Prod.mk.inj hdist).1

/-- Sharpness of the condition `‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖` on `WithLp 1 (ℚ_[p] × ℚ_[p])`:
for `a = (0, 0)` and `c = (1, 1)`, one has `‖a.fst - c.fst‖ = 1 = ‖a.snd - c.snd‖`, and the two
distinct points `b₁ = (1, 0)` and `b₂ = (0, 1)` both satisfy `‖c - a‖ = ‖c - b_i‖ + ‖b_i - a‖`
with identical distances `‖c - b_i‖ = 1` and `‖b_i - a‖ = 1`. -/
theorem planeL1_padic_not_unique_of_norm_coord_eq (p : ℕ) [Fact p.Prime] :
    let a : WithLp 1 (ℚ_[p] × ℚ_[p]) := 0
    let c : WithLp 1 (ℚ_[p] × ℚ_[p]) := WithLp.toLp 1 (1, 1)
    let b₁ : WithLp 1 (ℚ_[p] × ℚ_[p]) := WithLp.toLp 1 (1, 0)
    let b₂ : WithLp 1 (ℚ_[p] × ℚ_[p]) := WithLp.toLp 1 (0, 1)
    ‖a.fst - c.fst‖ = ‖a.snd - c.snd‖ ∧
      b₁ ≠ b₂ ∧
      ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖ ∧
      ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖ ∧
      ‖c - b₁‖ = 1 ∧ ‖c - b₂‖ = 1 ∧
      ‖b₁ - a‖ = 1 ∧ ‖b₂ - a‖ = 1 := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℚ_[p]) = 0 := congrArg (fun x : WithLp 1 (ℚ_[p] × ℚ_[p]) ↦ x.fst) h
    exact one_ne_zero h1
  · simp [norm_planeL1_eq_add]
  · simp [norm_planeL1_eq_add]
  · simp [norm_planeL1_eq_add]
  · simp [norm_planeL1_eq_add]
  · simp
  · simp

/-- Over any normed field `K`, `‖c - a‖` is a global lower bound for `x ↦ ‖c - x‖ + ‖x - a‖` on
`WithLp 1 (K × K)`. -/
theorem planeL1_norm_sub_le_norm_sub_add_norm_sub {K : Type*} [NormedField K]
    (a c x : WithLp 1 (K × K)) :
    ‖c - a‖ ≤ ‖c - x‖ + ‖x - a‖ :=
  norm_sub_triangle c x a

/-- Over any normed field `K`, a point `b : WithLp 1 (K × K)` minimizes `x ↦ ‖c - x‖ + ‖x - a‖`
globally on `WithLp 1 (K × K)` if and only if `‖c - a‖ = ‖c - b‖ + ‖b - a‖`. -/
theorem planeL1_forall_le_norm_sub_add_iff {K : Type*} [NormedField K]
    (a b c : WithLp 1 (K × K)) :
    (∀ x : WithLp 1 (K × K), ‖c - b‖ + ‖b - a‖ ≤ ‖c - x‖ + ‖x - a‖) ↔
      ‖c - a‖ = ‖c - b‖ + ‖b - a‖ := by
  refine ⟨fun h ↦ le_antisymm (norm_sub_triangle c b a) ?_,
    fun h x ↦ h ▸ norm_sub_triangle c x a⟩
  simpa using h a

/-- Formulation of `planeL1_forall_le_norm_sub_add_iff` using `IsMinOn` on `Set.univ`. -/
theorem planeL1_isMinOn_norm_sub_add_iff {K : Type*} [NormedField K]
    (a b c : WithLp 1 (K × K)) :
    IsMinOn (fun x : WithLp 1 (K × K) ↦ ‖c - x‖ + ‖x - a‖) Set.univ b ↔
      ‖c - a‖ = ‖c - b‖ + ‖b - a‖ := by
  simpa [IsMinOn, IsMinFilter] using planeL1_forall_le_norm_sub_add_iff a b c

/-- Over an ultrametric normed field `K`, the global minimizer set of `x ↦ ‖c - x‖ + ‖x - a‖` on
`WithLp 1 (K × K)` is `{a, c, (a.fst, c.snd), (c.fst, a.snd)}`. -/
theorem planeL1_setOf_minimizer_eq_four {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a c : WithLp 1 (K × K)) :
    {x : WithLp 1 (K × K) | ∀ y, ‖c - x‖ + ‖x - a‖ ≤ ‖c - y‖ + ‖y - a‖} =
      {a, c, WithLp.toLp 1 (a.fst, c.snd), WithLp.toLp 1 (c.fst, a.snd)} := by
  ext x
  simp only [Set.mem_ofPred_eq, planeL1_forall_le_norm_sub_add_iff,
    planeL1_betweenness_iff_mem_four]

/-- Over an ultrametric normed field `K`, when `a.fst ≠ c.fst` and `a.snd ≠ c.snd`, the global
minimizers of `x ↦ ‖c - x‖ + ‖x - a‖` strictly distinct from the endpoints `a, c` are precisely the
two off-diagonal rectangle vertices `(a.fst, c.snd)` and `(c.fst, a.snd)`. -/
theorem planeL1_setOf_ne_endpoints_minimizer_eq_two {K : Type*} [NormedField K]
    [IsUltrametricDist K] {a c : WithLp 1 (K × K)} (hf : a.fst ≠ c.fst) (hs : a.snd ≠ c.snd) :
    {x : WithLp 1 (K × K) | x ≠ a ∧ x ≠ c ∧ ∀ y, ‖c - x‖ + ‖x - a‖ ≤ ‖c - y‖ + ‖y - a‖} =
      {WithLp.toLp 1 (a.fst, c.snd), WithLp.toLp 1 (c.fst, a.snd)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    planeL1_forall_le_norm_sub_add_iff]
  refine ⟨fun ⟨hxa, hxc, hx⟩ ↦ ?_, ?_⟩
  · rcases (planeL1_betweenness_iff_of_ne hxa hxc).mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (WithLp.ofLp_injective 1 (Prod.ext h1 h2))
    · exact Or.inr (WithLp.ofLp_injective 1 (Prod.ext h1 h2))
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_, (planeL1_betweenness_iff a _ c).mpr ⟨Or.inl rfl, Or.inr rfl⟩⟩
      · intro h
        exact hs (by simpa using congrArg (fun z : WithLp 1 (K × K) ↦ z.snd) h.symm)
      · intro h
        exact hf (by simpa using congrArg (fun z : WithLp 1 (K × K) ↦ z.fst) h)
    · refine ⟨?_, ?_, (planeL1_betweenness_iff a _ c).mpr ⟨Or.inr rfl, Or.inl rfl⟩⟩
      · intro h
        exact hf (by simpa using congrArg (fun z : WithLp 1 (K × K) ↦ z.fst) h.symm)
      · intro h
        exact hs (by simpa using congrArg (fun z : WithLp 1 (K × K) ↦ z.snd) h)

/-- Over an ultrametric normed field `K`, the global minimizer set of `x ↦ ‖c - x‖ + ‖x - a‖` on
`WithLp 1 (K × K)` is a subsingleton (hence a unique point) if and only if `a = c`. -/
theorem planeL1_unique_minimizer_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a c : WithLp 1 (K × K)) :
    {x : WithLp 1 (K × K) | ∀ y, ‖c - x‖ + ‖x - a‖ ≤ ‖c - y‖ + ‖y - a‖}.Subsingleton ↔ a = c := by
  rw [planeL1_setOf_minimizer_eq_four]
  refine ⟨fun h ↦ h (by simp) (by simp), ?_⟩
  rintro rfl
  have h1 : WithLp.toLp 1 (a.fst, a.snd) = a := WithLp.ofLp_injective 1 rfl
  simp [h1, Set.subsingleton_singleton]

/-! ### Kubzdela's sphere-shift isometry on ultrametric normed spaces -/

/-- Kubzdela's sphere-shift map on a seminormed additive commutative group `E`: translates vectors
on the sphere `{v : E | ‖v‖ = ‖v₀‖}` by `e₀` and fixes all other vectors. -/
noncomputable def ultrametricSphereShift {E : Type*} [SeminormedAddCommGroup E]
    (e₀ v₀ v : E) : E :=
  if ‖v‖ = ‖v₀‖ then v + e₀ else v

/-- Unfolding lemma for `ultrametricSphereShift`. -/
theorem ultrametricSphereShift_def {E : Type*} [SeminormedAddCommGroup E] (e₀ v₀ v : E) :
    ultrametricSphereShift e₀ v₀ v = if ‖v‖ = ‖v₀‖ then v + e₀ else v := by
  rfl

/-- Evaluation of `ultrametricSphereShift e₀ v₀ v` when `‖v‖ = ‖v₀‖`. -/
theorem ultrametricSphereShift_of_norm_eq {E : Type*} [SeminormedAddCommGroup E] {e₀ v₀ v : E}
    (hv : ‖v‖ = ‖v₀‖) :
    ultrametricSphereShift e₀ v₀ v = v + e₀ := by
  rw [ultrametricSphereShift_def]
  split_ifs
  rfl

/-- Evaluation of `ultrametricSphereShift e₀ v₀ v` when `‖v‖ ≠ ‖v₀‖`. -/
theorem ultrametricSphereShift_of_norm_ne {E : Type*} [SeminormedAddCommGroup E] {e₀ v₀ v : E}
    (hv : ‖v‖ ≠ ‖v₀‖) :
    ultrametricSphereShift e₀ v₀ v = v := by
  rw [ultrametricSphereShift_def]
  split_ifs with h
  · exact absurd h hv
  · rfl

/-- Evaluation of `ultrametricSphereShift e₀ v₀` at `v₀`. -/
@[simp, grind =]
theorem ultrametricSphereShift_self {E : Type*} [SeminormedAddCommGroup E] (e₀ v₀ : E) :
    ultrametricSphereShift e₀ v₀ v₀ = v₀ + e₀ :=
  ultrametricSphereShift_of_norm_eq rfl

/-- When `‖e₀‖ < ‖v₀‖`, `ultrametricSphereShift e₀ v₀` fixes `0`. -/
@[simp, grind =]
theorem ultrametricSphereShift_zero_of_lt {E : Type*} [SeminormedAddCommGroup E] {e₀ v₀ : E}
    (h : ‖e₀‖ < ‖v₀‖) :
    ultrametricSphereShift e₀ v₀ 0 = 0 := by
  apply ultrametricSphereShift_of_norm_ne
  rw [norm_zero]
  exact ((norm_nonneg e₀).trans_lt h).ne

/-- On an ultrametric seminormed group `E`, if `‖e₀‖ < ‖v₀‖`, then `ultrametricSphereShift e₀ v₀`
preserves the norm of every vector. -/
@[simp, grind =]
theorem norm_ultrametricSphereShift {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) (v : E) :
    ‖ultrametricSphereShift e₀ v₀ v‖ = ‖v‖ := by
  rw [ultrametricSphereShift_def]
  split_ifs with hv
  · have hlt : ‖e₀‖ < ‖v‖ := hv ▸ h
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  · rfl

/-- On an ultrametric seminormed group `E`, if `‖e₀‖ < ‖v₀‖`, then `ultrametricSphereShift (-e₀) v₀`
is a left (and right) inverse of `ultrametricSphereShift e₀ v₀`. -/
@[simp, grind =]
theorem ultrametricSphereShift_neg_comp {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) (v : E) :
    ultrametricSphereShift (-e₀) v₀ (ultrametricSphereShift e₀ v₀ v) = v := by
  have hnorm : ‖ultrametricSphereShift e₀ v₀ v‖ = ‖v‖ := norm_ultrametricSphereShift h v
  by_cases hv : ‖v‖ = ‖v₀‖
  · rw [ultrametricSphereShift_of_norm_eq (hnorm.trans hv), ultrametricSphereShift_of_norm_eq hv,
      add_neg_cancel_right]
  · rw [ultrametricSphereShift_of_norm_ne (hnorm ▸ hv), ultrametricSphereShift_of_norm_ne hv]

private theorem norm_sub_add_eq_of_sphere_ne {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ u v : E} (h : ‖e₀‖ < ‖v₀‖) (hu : ‖u‖ = ‖v₀‖) (hv : ‖v‖ ≠ ‖v₀‖) :
    ‖(u + e₀) - v‖ = ‖u - v‖ := by
  have hlt : ‖e₀‖ < ‖u - v‖ := by
    rcases lt_or_gt_of_ne hv with hv_lt | hv_gt
    · have hne : ‖u‖ ≠ ‖-v‖ := by
        rw [norm_neg, hu]
        exact hv_lt.ne'
      have hmax : ‖u - v‖ = max ‖u‖ ‖v‖ := by
        simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [hmax, hu, max_eq_left hv_lt.le]
      exact h
    · have hne : ‖u‖ ≠ ‖-v‖ := by
        rw [norm_neg, hu]
        exact hv_gt.ne
      have hmax : ‖u - v‖ = max ‖u‖ ‖v‖ := by
        simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [hmax, hu, max_eq_right hv_gt.le]
      exact h.trans hv_gt
  calc
    ‖(u + e₀) - v‖ = ‖(u - v) + e₀‖ := by rw [add_sub_right_comm]
    _ = max ‖u - v‖ ‖e₀‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    _ = ‖u - v‖ := max_eq_left hlt.le

/-- Kubzdela's theorem: on any ultrametric seminormed additive commutative group `E`, if
`‖e₀‖ < ‖v₀‖`, then `ultrametricSphereShift e₀ v₀` is an isometry. -/
theorem isometry_ultrametricSphereShift {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) :
    Isometry (ultrametricSphereShift e₀ v₀) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hu : ‖u‖ = ‖v₀‖ <;> by_cases hv : ‖v‖ = ‖v₀‖
  · rw [ultrametricSphereShift_of_norm_eq hu, ultrametricSphereShift_of_norm_eq hv,
      add_sub_add_right_eq_sub]
  · rw [ultrametricSphereShift_of_norm_eq hu, ultrametricSphereShift_of_norm_ne hv]
    exact norm_sub_add_eq_of_sphere_ne h hu hv
  · rw [ultrametricSphereShift_of_norm_ne hu, ultrametricSphereShift_of_norm_eq hv,
      norm_sub_rev, norm_sub_rev u v]
    exact norm_sub_add_eq_of_sphere_ne h hv hu
  · rw [ultrametricSphereShift_of_norm_ne hu, ultrametricSphereShift_of_norm_ne hv]

/-- Kubzdela's sphere-shift map bundled as a bijective isometric equivalence `E ≃ᵢ E` when
`‖e₀‖ < ‖v₀‖` in an ultrametric seminormed group `E`. -/
noncomputable def ultrametricSphereShiftEquiv {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) : E ≃ᵢ E where
  toFun := ultrametricSphereShift e₀ v₀
  invFun := ultrametricSphereShift (-e₀) v₀
  left_inv := ultrametricSphereShift_neg_comp h
  right_inv v := by
    have hneg : ‖-e₀‖ < ‖v₀‖ := by simpa using h
    simpa using ultrametricSphereShift_neg_comp hneg v
  isometry_toFun := isometry_ultrametricSphereShift h

/-- Pointwise evaluation of `ultrametricSphereShiftEquiv`. -/
@[simp, grind =]
theorem ultrametricSphereShiftEquiv_apply {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) (v : E) :
    ultrametricSphereShiftEquiv h v = ultrametricSphereShift e₀ v₀ v := by
  rfl

/-- Inverse of `ultrametricSphereShiftEquiv h` is `ultrametricSphereShiftEquiv` for `-e₀`. -/
@[simp, grind =]
theorem ultrametricSphereShiftEquiv_symm_apply {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) (v : E) :
    (ultrametricSphereShiftEquiv h).symm v = ultrametricSphereShift (-e₀) v₀ v := by
  rfl

/-- Every `ultrametricSphereShiftEquiv h` (`‖e₀‖ < ‖v₀‖`) is a centred isometry (`T 0 = 0`). -/
theorem isCentredIsometry_ultrametricSphereShiftEquiv {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {e₀ v₀ : E} (h : ‖e₀‖ < ‖v₀‖) :
    IsCentredIsometry (ultrametricSphereShiftEquiv h) := by
  rw [isCentredIsometry_iff, ultrametricSphereShiftEquiv_apply]
  exact ultrametricSphereShift_zero_of_lt h

/-- Concrete instantiation on the `p`-adic supremum plane `(ℚ_[p]^2, ‖·‖_∞)`
(`SpaceLInfty 2 ℚ_[p]`): Kubzdela's sphere-shift isometry with `v₀ = (1, 0)` and `e₀ = (0, p)` is
a centred bijective isometry of `SpaceLInfty 2 ℚ_[p]` that maps `(1, 0)` to `(1, p)`,
demonstrating that centred bijective isometries of ultrametric normed spaces need not preserve
coordinate axes. -/
theorem padic_spaceLInfty_sphereShift_breaks_axes (p : ℕ) [hp : Fact p.Prime] :
    ∃ T : SpaceLInfty 2 ℚ_[p] ≃ᵢ SpaceLInfty 2 ℚ_[p],
      IsCentredIsometry T ∧
      T (PiLp.single ∞ 0 1) 0 = 1 ∧
      T (PiLp.single ∞ 0 1) 1 = (p : ℚ_[p]) ∧
      T (PiLp.single ∞ 0 1) 0 ≠ 0 ∧
      T (PiLp.single ∞ 0 1) 1 ≠ 0 ∧
      ¬ (∀ i : Fin 2, ∃ j : Fin 2, ∀ c : ℚ_[p], ∃ d : ℚ_[p],
          T (PiLp.single ∞ i c) = PiLp.single ∞ j d) := by
  let _ : IsUltrametricDist (SpaceLInfty 2 ℚ_[p]) := isUltrametricDist_piLp_infty
  let e₀ : SpaceLInfty 2 ℚ_[p] := PiLp.single ∞ 1 (p : ℚ_[p])
  let v₀ : SpaceLInfty 2 ℚ_[p] := PiLp.single ∞ 0 (1 : ℚ_[p])
  have hlt : ‖e₀‖ < ‖v₀‖ := by
    simp only [e₀, v₀, PiLp.norm_single, Padic.norm_p, norm_one]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
  let T : SpaceLInfty 2 ℚ_[p] ≃ᵢ SpaceLInfty 2 ℚ_[p] := ultrametricSphereShiftEquiv hlt
  have hTv₀ : T v₀ = v₀ + e₀ := by
    simp [T]
  have h0 : T v₀ 0 = 1 := by
    rw [hTv₀]
    simp [v₀, e₀]
  have h1 : T v₀ 1 = (p : ℚ_[p]) := by
    rw [hTv₀]
    simp [v₀, e₀]
  have hp_ne : (p : ℚ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
  refine ⟨T, isCentredIsometry_ultrametricSphereShiftEquiv hlt, h0, h1,
    h0.symm ▸ one_ne_zero, h1.symm ▸ hp_ne, ?_⟩
  intro haxes
  obtain ⟨j, hj⟩ := haxes 0
  obtain ⟨d, hd⟩ := hj 1
  change T v₀ = PiLp.single ∞ j d at hd
  fin_cases j
  · have hzero : T v₀ 1 = 0 := by simp [hd]
    exact hp_ne (h1.symm.trans hzero)
  · have hzero : T v₀ 0 = 0 := by simp [hd]
    exact one_ne_zero (h0.symm.trans hzero)

/-! ### Axial isometries for norms absolute with respect to a basis, and real vs complex rigidity -/

/-- On any space `X` whose seminorm is absolute with respect to a finite basis `b`, applying
arbitrary scalar bijective isometries `τ i : K ≃ᵢ K` independently to each `b`-coordinate and
translating by `v₀ : X` yields a bijective isometry `X ≃ᵢ X`. -/
noncomputable def axialIsometryOfAbsoluteBasis {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsAbsoluteWrtBasis b) (v₀ : X) (τ : ι → (K ≃ᵢ K)) : X ≃ᵢ X where
  toFun x := v₀ + b.equivFun.symm (fun i ↦ τ i (b.equivFun x i))
  invFun y := b.equivFun.symm (fun i ↦ (τ i).symm (b.equivFun (y - v₀) i))
  left_inv x := by
    simp only [add_sub_cancel_left, LinearEquiv.apply_symm_apply, IsometryEquiv.symm_apply_apply]
    exact b.equivFun.symm_apply_apply x
  right_inv y := by
    simp only [LinearEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply, add_sub_cancel]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    conv_rhs => rw [← b.equivFun.symm_apply_apply (x - y)]
    refine (isAbsoluteWrtBasis_iff_equivFun_symm b).mp hb _ _ fun i ↦ ?_
    change ‖τ i (b.equivFun x i) - τ i (b.equivFun y i)‖ = ‖b.equivFun (x - y) i‖
    rw [← dist_eq_norm, (τ i).dist_eq, dist_eq_norm, map_sub, Pi.sub_apply]

/-- Pointwise evaluation of `axialIsometryOfAbsoluteBasis`. -/
@[simp, grind =]
theorem axialIsometryOfAbsoluteBasis_apply {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsAbsoluteWrtBasis b) (v₀ : X) (τ : ι → (K ≃ᵢ K)) (x : X) :
    axialIsometryOfAbsoluteBasis hb v₀ τ x =
      v₀ + b.equivFun.symm (fun i ↦ τ i (b.equivFun x i)) := by
  rfl

/-- Inverse evaluation of `axialIsometryOfAbsoluteBasis`. -/
@[simp, grind =]
theorem axialIsometryOfAbsoluteBasis_symm_apply {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsAbsoluteWrtBasis b) (v₀ : X) (τ : ι → (K ≃ᵢ K)) (y : X) :
    (axialIsometryOfAbsoluteBasis hb v₀ τ).symm y =
      b.equivFun.symm (fun i ↦ (τ i).symm (b.equivFun (y - v₀) i)) := by
  rfl

/-- Coordinate formula for `axialIsometryOfAbsoluteBasis` in the basis `b`. -/
@[grind =]
theorem equivFun_axialIsometryOfAbsoluteBasis {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsAbsoluteWrtBasis b) (v₀ : X) (τ : ι → (K ≃ᵢ K)) (x : X) (i : ι) :
    b.equivFun (axialIsometryOfAbsoluteBasis hb v₀ τ x) i =
      b.equivFun v₀ i + τ i (b.equivFun x i) := by
  rw [axialIsometryOfAbsoluteBasis_apply, map_add, b.equivFun.apply_symm_apply, Pi.add_apply]

/-- Untranslated axial isometry `axialIsometryOfAbsoluteBasis hb 0 τ` is centred if and only if
every scalar coordinate isometry `τ i` is centred. -/
theorem isCentredIsometry_axialIsometryOfAbsoluteBasis_zero_iff {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsAbsoluteWrtBasis b) (τ : ι → (K ≃ᵢ K)) :
    IsCentredIsometry (axialIsometryOfAbsoluteBasis hb 0 τ) ↔
      ∀ i : ι, IsCentredIsometry (τ i) := by
  rw [isCentredIsometry_iff, axialIsometryOfAbsoluteBasis_apply, zero_add, map_zero,
    LinearEquiv.map_eq_zero_iff, funext_iff]
  simp only [Pi.zero_apply, isCentredIsometry_iff]

/-- Specialization of `axialIsometryOfAbsoluteBasis` to `PiLp p (fun _ : ι ↦ K)` for any `1 ≤ p`:
since every `ℓ^p` norm (`1 ≤ p ≤ ∞`) is absolute with respect to the standard basis, every `PiLp p`
space admits all translated coordinatewise scalar isometries. -/
noncomputable def piLp_axialIsometry {K ι : Type*} [NormedField K] [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v₀ : PiLp p (fun _ : ι ↦ K)) (τ : ι → (K ≃ᵢ K)) :
    PiLp p (fun _ : ι ↦ K) ≃ᵢ PiLp p (fun _ : ι ↦ K) :=
  axialIsometryOfAbsoluteBasis (isAbsoluteWrtBasis_piLp_basisFun p) v₀ τ

/-- Unfolding identity for `piLp_axialIsometry`. -/
theorem piLp_axialIsometry_def {K ι : Type*} [NormedField K] [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v₀ : PiLp p (fun _ : ι ↦ K)) (τ : ι → (K ≃ᵢ K)) :
    piLp_axialIsometry p v₀ τ =
      axialIsometryOfAbsoluteBasis (isAbsoluteWrtBasis_piLp_basisFun p) v₀ τ := by
  rfl

/-- Coordinate evaluation of `piLp_axialIsometry`. -/
@[simp, grind =]
theorem piLp_axialIsometry_apply {K ι : Type*} [NormedField K] [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v₀ : PiLp p (fun _ : ι ↦ K)) (τ : ι → (K ≃ᵢ K))
    (x : PiLp p (fun _ : ι ↦ K)) (i : ι) :
    piLp_axialIsometry p v₀ τ x i = v₀ i + τ i (x i) := by
  simp [piLp_axialIsometry]

/-- Inverse coordinate evaluation of `(piLp_axialIsometry p v₀ τ).symm`. -/
@[simp, grind =]
theorem piLp_axialIsometry_symm_apply {K ι : Type*} [NormedField K] [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v₀ : PiLp p (fun _ : ι ↦ K)) (τ : ι → (K ≃ᵢ K))
    (y : PiLp p (fun _ : ι ↦ K)) (i : ι) :
    (piLp_axialIsometry p v₀ τ).symm y i = (τ i).symm (y i - v₀ i) := by
  simp [piLp_axialIsometry]

/-- Centredness characterization of `piLp_axialIsometry p 0 τ`. -/
@[grind =]
theorem isCentredIsometry_piLp_axialIsometry_zero_iff {K ι : Type*} [NormedField K] [Fintype ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (τ : ι → (K ≃ᵢ K)) :
    IsCentredIsometry (piLp_axialIsometry p 0 τ) ↔ ∀ i : ι, IsCentredIsometry (τ i) :=
  isCentredIsometry_axialIsometryOfAbsoluteBasis_zero_iff _ τ

/-- Classification of scalar bijective isometries `ℝ ≃ᵢ ℝ`: every bijective isometry of `ℝ` is
affine of the form `x ↦ x + τ 0` or `x ↦ -x + τ 0`. -/
theorem real_isometryEquiv_eq_add_or_neg_add (τ : ℝ ≃ᵢ ℝ) :
    (∀ x : ℝ, τ x = x + τ 0) ∨ (∀ x : ℝ, τ x = -x + τ 0) := by
  let L : ℝ ≃ₗᵢ[ℝ] ℝ := τ.toRealLinearIsometryEquiv
  have hLx : ∀ x : ℝ, τ x = x * L 1 + τ 0 := fun x ↦ by
    have h1 : L x = τ x - τ 0 := τ.toRealLinearIsometryEquiv_apply x
    have h2 : L x = x * L 1 := by
      simpa [smul_eq_mul] using L.map_smul x (1 : ℝ)
    linarith
  have hnorm : |L 1| = 1 := by
    rw [← Real.norm_eq_abs, L.norm_map, norm_one]
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with h1 | h1
  · exact Or.inl fun x ↦ by simp [hLx x, h1]
  · exact Or.inr fun x ↦ by simp [hLx x, h1]

/-- **Mazur–Ulam affine rigidity for real normed spaces**: every bijective isometry between real
normed spaces is an affine isometric equivalence. -/
theorem real_banach_isometryEquiv_isAffine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E ≃ᵢ F) :
    ∃ g : E ≃ᵃⁱ[ℝ] F, ∀ x : E, g x = f x :=
  ⟨f.toRealAffineIsometryEquiv, fun _ ↦ rfl⟩

/-- Complex conjugation `Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ` is a surjective `ℝ`-linear (hence centred)
isometry of the complex Banach space `ℂ` that is not `ℂ`-linear. -/
theorem complex_conjLIE_not_complexLinear :
    IsCentredIsometry Complex.conjLIE.toIsometryEquiv ∧
      Complex.conjLIE (Complex.I • (1 : ℂ)) ≠ Complex.I • Complex.conjLIE 1 ∧
      ¬ ∃ L : ℂ →ₗ[ℂ] ℂ, ∀ z : ℂ, L z = Complex.conjLIE z := by
  have hI : Complex.conjLIE (Complex.I • (1 : ℂ)) ≠ Complex.I • Complex.conjLIE 1 := by
    simp only [smul_eq_mul, mul_one, Complex.conjLIE_apply, map_one, Complex.conj_I]
    intro h
    have hre := congrArg Complex.im h
    norm_num at hre
  refine ⟨isCentredIsometry_toIsometryEquiv Complex.conjLIE, hI, ?_⟩
  rintro ⟨L, hL⟩
  apply hI
  rw [← hL, ← hL, L.map_smul]

/-! ### Counterexamples for statement refinements and intended-domain `ℚ_[p]` benchmarks -/

/-- For every prime `p`, the coordinate-swap isometry `planeL1CoordSwap ℚ_[p]` is a centred
bijective isometry of `PlaneL1 ℚ_[p]` that cannot be written in the unswapped form
`c + (f a, g b)` for any translation `c : PlaneL1 ℚ_[p]` and maps `f, g : ℚ_[p] → ℚ_[p]` (in
particular, `planeL1CoordSwap ℚ_[p]` equals neither `planeL1DirectIsometry c τ₁ τ₂` nor
`planeL1DirectIsometry c τ₂ τ₁` for any `c` and `τ₁, τ₂ : ℚ_[p] ≃ᵢ ℚ_[p]`). -/
theorem planeL1CoordSwap_padic_not_arbitrary_axial (p : ℕ) [Fact p.Prime] :
    IsCentredIsometry (planeL1CoordSwap ℚ_[p]) ∧
      (¬ ∃ (c : PlaneL1 ℚ_[p]) (f g : ℚ_[p] → ℚ_[p]),
        ∀ a b : ℚ_[p],
          planeL1CoordSwap ℚ_[p] (WithLp.toLp 1 (a, b)) = c + WithLp.toLp 1 (f a, g b)) ∧
      (¬ ∃ (c : PlaneL1 ℚ_[p]) (τ₁ τ₂ : ℚ_[p] ≃ᵢ ℚ_[p]),
        planeL1CoordSwap ℚ_[p] = planeL1DirectIsometry c τ₁ τ₂ ∨
          planeL1CoordSwap ℚ_[p] = planeL1DirectIsometry c τ₂ τ₁) := by
  obtain ⟨h0, hfg⟩ := planeL1CoordSwap_not_eq_unswapped ℚ_[p]
  obtain ⟨_, hd₁, hd₂⟩ := planeL1CoordSwap_not_eq_unswapped_padic p
  refine ⟨h0, hfg, ?_⟩
  rintro ⟨c, τ₁, τ₂, h | h⟩
  · exact hd₁ ⟨c, τ₁, τ₂, h⟩
  · exact hd₂ ⟨c, τ₁, τ₂, h⟩

/-- Over the Archimedean valued field `(ℚ, |·|)`, the three pairwise-distinct points `x = (0, 0)`,
`y = (2, 2)`, and `z = (1, 1)` in `PlaneL1 ℚ` satisfy `‖x - y‖ = ‖x - z‖ + ‖y - z‖`, yet `z` shares
neither coordinate with `x` or `y`. -/
theorem planeL1_rat_betweenness_counterexample :
    let x : PlaneL1 ℚ := WithLp.toLp 1 (0, 0)
    let y : PlaneL1 ℚ := WithLp.toLp 1 (2, 2)
    let z : PlaneL1 ℚ := WithLp.toLp 1 (1, 1)
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ∧
      z.fst ≠ x.fst ∧ z.fst ≠ y.fst ∧ z.snd ≠ x.snd ∧ z.snd ≠ y.snd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h
    have h1 : (0 : ℚ) = 2 := congrArg (fun u : PlaneL1 ℚ ↦ u.fst) h
    norm_num at h1
  · intro h
    have h1 : (0 : ℚ) = 1 := congrArg (fun u : PlaneL1 ℚ ↦ u.fst) h
    norm_num at h1
  · intro h
    have h1 : (2 : ℚ) = 1 := congrArg (fun u : PlaneL1 ℚ ↦ u.fst) h
    norm_num at h1
  · simp only [norm_planeL1_eq_add]
    change ‖(0 : ℚ) - 2‖ + ‖(0 : ℚ) - 2‖ =
      (‖(0 : ℚ) - 1‖ + ‖(0 : ℚ) - 1‖) + (‖(2 : ℚ) - 1‖ + ‖(2 : ℚ) - 1‖)
    simp only [← Rat.norm_cast_real]
    push_cast
    norm_num

/-- Over `(ℝ, |·|)`, `x = (0, 0)`, `y = (2, 2)`, and `z = (1, 1)` in `PlaneL1 ℝ` are pairwise
distinct and satisfy `‖x - y‖ = ‖x - z‖ + ‖y - z‖` while sharing no coordinates. -/
theorem planeL1_real_betweenness_counterexample :
    let x : PlaneL1 ℝ := WithLp.toLp 1 (0, 0)
    let y : PlaneL1 ℝ := WithLp.toLp 1 (2, 2)
    let z : PlaneL1 ℝ := WithLp.toLp 1 (1, 1)
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ‖x - y‖ = ‖x - z‖ + ‖y - z‖ ∧
      z.fst ≠ x.fst ∧ z.fst ≠ y.fst ∧ z.snd ≠ x.snd ∧ z.snd ≠ y.snd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h
    have h1 : (0 : ℝ) = 2 := congrArg (fun u : PlaneL1 ℝ ↦ u.fst) h
    norm_num at h1
  · intro h
    have h1 : (0 : ℝ) = 1 := congrArg (fun u : PlaneL1 ℝ ↦ u.fst) h
    norm_num at h1
  · intro h
    have h1 : (2 : ℝ) = 1 := congrArg (fun u : PlaneL1 ℝ ↦ u.fst) h
    norm_num at h1
  · simp [norm_planeL1_eq_add]
    norm_num

/-- In `PlaneL1 ℚ` without ultrametricity, `a = (0, 0)` and `c = (2, 1)` satisfy
`‖a.fst - c.fst‖ = 2 ≠ 1 = ‖a.snd - c.snd‖`, yet the distinct points `b₁ = (1, 1)` and
`b₂ = (2, 0)` both satisfy `‖c - a‖ = ‖c - b_i‖ + ‖b_i - a‖` with `‖c - b₁‖ = 1 = ‖c - b₂‖` and
`‖b₁ - a‖ = 2 = ‖b₂ - a‖`. -/
theorem planeL1_rat_unique_determination_counterexample :
    let a : PlaneL1 ℚ := WithLp.toLp 1 (0, 0)
    let c : PlaneL1 ℚ := WithLp.toLp 1 (2, 1)
    let b₁ : PlaneL1 ℚ := WithLp.toLp 1 (1, 1)
    let b₂ : PlaneL1 ℚ := WithLp.toLp 1 (2, 0)
    ‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖ ∧
      b₁ ≠ b₂ ∧
      ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖ ∧
      ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖ ∧
      ‖c - b₁‖ = ‖c - b₂‖ ∧
      ‖b₁ - a‖ = ‖b₂ - a‖ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖(0 : ℚ) - 2‖ ≠ ‖(0 : ℚ) - 1‖
    simp only [← Rat.norm_cast_real]
    push_cast
    norm_num
  · intro h
    have h1 : (1 : ℚ) = 2 := congrArg (fun u : PlaneL1 ℚ ↦ u.fst) h
    norm_num at h1
  · simp only [norm_planeL1_eq_add]
    change ‖(2 : ℚ) - 0‖ + ‖(1 : ℚ) - 0‖ =
      (‖(2 : ℚ) - 1‖ + ‖(1 : ℚ) - 1‖) + (‖(1 : ℚ) - 0‖ + ‖(1 : ℚ) - 0‖)
    simp only [← Rat.norm_cast_real]
    push_cast
    norm_num
  · simp only [norm_planeL1_eq_add]
    change ‖(2 : ℚ) - 0‖ + ‖(1 : ℚ) - 0‖ =
      (‖(2 : ℚ) - 2‖ + ‖(1 : ℚ) - 0‖) + (‖(2 : ℚ) - 0‖ + ‖(0 : ℚ) - 0‖)
    simp only [← Rat.norm_cast_real]
    push_cast
    norm_num
  · simp only [norm_planeL1_eq_add]
    change ‖(2 : ℚ) - 1‖ + ‖(1 : ℚ) - 1‖ = ‖(2 : ℚ) - 2‖ + ‖(1 : ℚ) - 0‖
    simp only [← Rat.norm_cast_real]
    push_cast
    norm_num
  · simp only [norm_planeL1_eq_add]
    change ‖(1 : ℚ) - 0‖ + ‖(1 : ℚ) - 0‖ = ‖(2 : ℚ) - 0‖ + ‖(0 : ℚ) - 0‖
    simp only [← Rat.norm_cast_real]
    push_cast
    norm_num

/-- Real counterpart of `planeL1_rat_unique_determination_counterexample` on `PlaneL1 ℝ`. -/
theorem planeL1_real_unique_determination_counterexample :
    let a : PlaneL1 ℝ := WithLp.toLp 1 (0, 0)
    let c : PlaneL1 ℝ := WithLp.toLp 1 (2, 1)
    let b₁ : PlaneL1 ℝ := WithLp.toLp 1 (1, 1)
    let b₂ : PlaneL1 ℝ := WithLp.toLp 1 (2, 0)
    ‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖ ∧
      b₁ ≠ b₂ ∧
      ‖c - a‖ = ‖c - b₁‖ + ‖b₁ - a‖ ∧
      ‖c - a‖ = ‖c - b₂‖ + ‖b₂ - a‖ ∧
      ‖c - b₁‖ = ‖c - b₂‖ ∧
      ‖b₁ - a‖ = ‖b₂ - a‖ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖(0 : ℝ) - 2‖ ≠ ‖(0 : ℝ) - 1‖
    norm_num
  · intro h
    have h1 : (1 : ℝ) = 2 := congrArg (fun u : PlaneL1 ℝ ↦ u.fst) h
    norm_num at h1
  · simp only [norm_planeL1_eq_add]
    change ‖(2 : ℝ) - 0‖ + ‖(1 : ℝ) - 0‖ =
      (‖(2 : ℝ) - 1‖ + ‖(1 : ℝ) - 1‖) + (‖(1 : ℝ) - 0‖ + ‖(1 : ℝ) - 0‖)
    norm_num
  · simp only [norm_planeL1_eq_add]
    change ‖(2 : ℝ) - 0‖ + ‖(1 : ℝ) - 0‖ =
      (‖(2 : ℝ) - 2‖ + ‖(1 : ℝ) - 0‖) + (‖(2 : ℝ) - 0‖ + ‖(0 : ℝ) - 0‖)
    norm_num
  · simp only [norm_planeL1_eq_add]
    change ‖(2 : ℝ) - 1‖ + ‖(1 : ℝ) - 1‖ = ‖(2 : ℝ) - 2‖ + ‖(1 : ℝ) - 0‖
    norm_num
  · simp only [norm_planeL1_eq_add]
    change ‖(1 : ℝ) - 0‖ + ‖(1 : ℝ) - 0‖ = ‖(2 : ℝ) - 0‖ + ‖(0 : ℝ) - 0‖
    norm_num

/-- For every prime `p`, taking `a = (0, 0)` and `c = (1, p)` in `PlaneL1 ℚ_[p]`:
1. `‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖`,
2. the endpoint `b = a` satisfies `‖c - a‖ = ‖c - b‖ + ‖b - a‖` without sharing one coordinate
   with `a` and the other with `c`, and
3. the global minimizer set of `x ↦ ‖c - x‖ + ‖x - a‖` consists of four pairwise-distinct points
   `{a, c, (0, p), (1, 0)}`. -/
theorem planeL1_padic_endpoint_betweenness_and_four_minimizers (p : ℕ) [hp : Fact p.Prime] :
    let a : PlaneL1 ℚ_[p] := 0
    let c : PlaneL1 ℚ_[p] := WithLp.toLp 1 (1, (p : ℚ_[p]))
    let u : PlaneL1 ℚ_[p] := WithLp.toLp 1 (0, (p : ℚ_[p]))
    let v : PlaneL1 ℚ_[p] := WithLp.toLp 1 (1, 0)
    ‖a.fst - c.fst‖ ≠ ‖a.snd - c.snd‖ ∧
      ‖c - a‖ = ‖c - a‖ + ‖a - a‖ ∧
      ¬ ((a.fst = a.fst ∧ a.snd = c.snd) ∨ (a.fst = c.fst ∧ a.snd = a.snd)) ∧
      {x : PlaneL1 ℚ_[p] | ∀ y, ‖c - x‖ + ‖x - a‖ ≤ ‖c - y‖ + ‖y - a‖} = {a, c, u, v} ∧
      a ≠ c ∧ a ≠ u ∧ a ≠ v ∧ c ≠ u ∧ c ≠ v ∧ u ≠ v := by
  dsimp only
  have hp_ne : (p : ℚ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖(0 : ℚ_[p]) - 1‖ ≠ ‖(0 : ℚ_[p]) - (p : ℚ_[p])‖
    simp only [zero_sub, norm_neg, norm_one]
    exact hp_lt.ne'
  · simp [hp_ne.symm]
  · simpa using planeL1_setOf_minimizer_eq_four (0 : PlaneL1 ℚ_[p])
      (WithLp.toLp 1 (1, (p : ℚ_[p])))
  · intro h
    exact zero_ne_one (congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.fst) h)
  · intro h
    exact hp_ne.symm (congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.snd) h)
  · intro h
    exact zero_ne_one (congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.fst) h)
  · intro h
    exact one_ne_zero (congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.fst) h)
  · intro h
    exact hp_ne (congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.snd) h)
  · intro h
    exact zero_ne_one (congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.fst) h)

/-- One-dimensional `p`-adic Kubzdela sphere-shift isometry `τ_p : ℚ_[p] ≃ᵢ ℚ_[p]` shifting the
unit sphere `{x : ℚ_[p] | ‖x‖ = 1}` by `p` (`‖p‖ = p⁻¹ < 1`): `τ_p` is a centred bijective
isometry of `ℚ_[p]` that is neither additive (`τ_p (1 + (-1)) ≠ τ_p 1 + τ_p (-1)`) nor
`ℚ_[p]`-homogeneous (`τ_p (p * 1) ≠ p * τ_p 1`). -/
theorem padic_scalar_sphereShift_not_additive_not_homogeneous (p : ℕ) [hp : Fact p.Prime] :
    ∃ τ : ℚ_[p] ≃ᵢ ℚ_[p],
      IsCentredIsometry τ ∧
      τ (1 + (-1)) ≠ τ 1 + τ (-1) ∧
      τ ((p : ℚ_[p]) * 1) ≠ (p : ℚ_[p]) * τ 1 := by
  have hlt : ‖(p : ℚ_[p])‖ < ‖(1 : ℚ_[p])‖ := by
    simpa using Padic.norm_p_lt_one (p := p)
  let τ : ℚ_[p] ≃ᵢ ℚ_[p] := ultrametricSphereShiftEquiv hlt
  have hτ_centred : IsCentredIsometry τ := isCentredIsometry_ultrametricSphereShiftEquiv hlt
  have hτ0 : τ 0 = 0 := hτ_centred.map_zero
  have hτ1 : τ 1 = 1 + (p : ℚ_[p]) := by
    simp [τ]
  have hτneg1 : τ (-1) = -1 + (p : ℚ_[p]) := by
    change ultrametricSphereShift (p : ℚ_[p]) 1 (-1) = -1 + (p : ℚ_[p])
    exact ultrametricSphereShift_of_norm_eq (by simp)
  have hτp : τ (p : ℚ_[p]) = (p : ℚ_[p]) := by
    change ultrametricSphereShift (p : ℚ_[p]) 1 (p : ℚ_[p]) = (p : ℚ_[p])
    exact ultrametricSphereShift_of_norm_ne hlt.ne
  have hp_ne : (p : ℚ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
  have h2_ne : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  refine ⟨τ, hτ_centred, ?_, ?_⟩
  · rw [add_neg_cancel, hτ0, hτ1, hτneg1]
    intro h
    have h2p : (2 : ℚ_[p]) * (p : ℚ_[p]) = 0 := by linear_combination -h
    exact mul_ne_zero h2_ne hp_ne h2p
  · rw [mul_one, hτp, hτ1]
    intro h
    have hp2 : (p : ℚ_[p]) * (p : ℚ_[p]) = 0 := by linear_combination -h
    exact mul_ne_zero hp_ne hp_ne hp2

/-- Intended-domain joint benchmark on `PlaneL1 ℚ_[p]`: for every prime `p`,
1. `ℚ_[p]` is a non-Archimedean ultrametric valued field,
2. `PlaneL1 ℚ_[p]` is a genuinely non-ultrametric normed space over `ℚ_[p]`, and
3. `planeL1DirectIsometry 0 τ (IsometryEquiv.refl ℚ_[p])` yields an explicit centred bijective
   isometry `Φ : PlaneL1 ℚ_[p] ≃ᵢ PlaneL1 ℚ_[p]` that is neither additive nor
   `ℚ_[p]`-homogeneous, hence not `ℚ_[p]`-linear (contrasting with the classical real Mazur–Ulam
   theorem). -/
theorem padic_planeL1_nonUltrametric_nonLinear_centred_isometry (p : ℕ) [Fact p.Prime] :
    IsNonArchimedeanValuedField ℚ_[p] ∧
      IsUltrametricDist ℚ_[p] ∧
      ¬ IsUltrametricDist (PlaneL1 ℚ_[p]) ∧
      ∃ Φ : PlaneL1 ℚ_[p] ≃ᵢ PlaneL1 ℚ_[p],
        IsCentredIsometry Φ ∧
        (∃ x y : PlaneL1 ℚ_[p], Φ (x + y) ≠ Φ x + Φ y) ∧
        (∃ (c : ℚ_[p]) (x : PlaneL1 ℚ_[p]), Φ (c • x) ≠ c • Φ x) ∧
        ¬ ∃ L : PlaneL1 ℚ_[p] →ₗ[ℚ_[p]] PlaneL1 ℚ_[p], ∀ x : PlaneL1 ℚ_[p], L x = Φ x := by
  have hNA : IsNonArchimedeanValuedField ℚ_[p] :=
    (isNonArchimedeanValuedField_iff_isUltrametricDist ℚ_[p]).mpr inferInstance
  obtain ⟨τ, hτ0, hadd, hsmul⟩ := padic_scalar_sphereShift_not_additive_not_homogeneous p
  let Φ : PlaneL1 ℚ_[p] ≃ᵢ PlaneL1 ℚ_[p] :=
    planeL1DirectIsometry 0 τ (IsometryEquiv.refl ℚ_[p])
  have hΦ0 : IsCentredIsometry Φ := by
    rw [isCentredIsometry_iff]
    dsimp only [Φ]
    rw [planeL1DirectIsometry_apply, zero_add, WithLp.zero_fst, WithLp.zero_snd, hτ0.map_zero]
    exact WithLp.ofLp_injective 1 (Prod.ext rfl rfl)
  have hΦ_fst : ∀ a b : ℚ_[p], (Φ (WithLp.toLp 1 (a, b))).fst = τ a := fun a b ↦ by
    rw [planeL1DirectIsometry_fst, WithLp.zero_fst, zero_add, WithLp.toLp_fst]
  have hnot_add : ∃ x y : PlaneL1 ℚ_[p], Φ (x + y) ≠ Φ x + Φ y := by
    refine ⟨WithLp.toLp 1 (1, 0), WithLp.toLp 1 (-1, 0), fun h ↦ hadd ?_⟩
    have hfst := congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.fst) h
    have hlhs : (WithLp.toLp 1 ((1 : ℚ_[p]), (0 : ℚ_[p])) + WithLp.toLp 1 (-1, 0)) =
        WithLp.toLp 1 (1 + (-1), 0) :=
      WithLp.ofLp_injective 1 (Prod.ext rfl (add_zero 0))
    rw [hlhs, hΦ_fst, WithLp.add_fst, hΦ_fst, hΦ_fst] at hfst
    exact hfst
  have hnot_smul : ∃ (c : ℚ_[p]) (x : PlaneL1 ℚ_[p]), Φ (c • x) ≠ c • Φ x := by
    refine ⟨(p : ℚ_[p]), WithLp.toLp 1 (1, 0), fun h ↦ hsmul ?_⟩
    have hfst := congrArg (fun z : PlaneL1 ℚ_[p] ↦ z.fst) h
    have hlhs : (p : ℚ_[p]) • WithLp.toLp 1 ((1 : ℚ_[p]), (0 : ℚ_[p])) =
        WithLp.toLp 1 ((p : ℚ_[p]) * 1, 0) :=
      WithLp.ofLp_injective 1 (Prod.ext rfl (mul_zero _))
    rw [hlhs, hΦ_fst, WithLp.smul_fst, smul_eq_mul, hΦ_fst] at hfst
    exact hfst
  refine ⟨hNA, inferInstance, not_isUltrametricDist_planeL1_padic p, Φ, hΦ0, hnot_add,
    hnot_smul, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨c, x, hcx⟩ := hnot_smul
  apply hcx
  rw [← hL, ← hL, L.map_smul]

/-- Intended-domain joint benchmark on `SpaceL1 n ℚ_[p]` (`2 ≤ n`), constructed via
`spaceL1MonomialIsometry (Equiv.refl (Fin n)) τVec`: higher-dimensional `p`-adic `ℓ^1` counterpart
of `padic_planeL1_nonUltrametric_nonLinear_centred_isometry`. -/
theorem padic_spaceL1_nonUltrametric_nonLinear_centred_isometry (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 2 ≤ n) :
    IsNonArchimedeanValuedField ℚ_[p] ∧
      IsUltrametricDist ℚ_[p] ∧
      ¬ IsUltrametricDist (SpaceL1 n ℚ_[p]) ∧
      ∃ Ψ : SpaceL1 n ℚ_[p] ≃ᵢ SpaceL1 n ℚ_[p],
        IsCentredIsometry Ψ ∧
        (∃ x y : SpaceL1 n ℚ_[p], Ψ (x + y) ≠ Ψ x + Ψ y) ∧
        (∃ (c : ℚ_[p]) (x : SpaceL1 n ℚ_[p]), Ψ (c • x) ≠ c • Ψ x) ∧
        ¬ ∃ L : SpaceL1 n ℚ_[p] →ₗ[ℚ_[p]] SpaceL1 n ℚ_[p], ∀ x : SpaceL1 n ℚ_[p], L x = Ψ x := by
  have hNA : IsNonArchimedeanValuedField ℚ_[p] :=
    (isNonArchimedeanValuedField_iff_isUltrametricDist ℚ_[p]).mpr inferInstance
  obtain ⟨τ, hτ0, hadd, hsmul⟩ := padic_scalar_sphereShift_not_additive_not_homogeneous p
  let i₀ : Fin n := ⟨0, by omega⟩
  let τVec : Fin n → (ℚ_[p] ≃ᵢ ℚ_[p]) := fun i ↦
    if i = i₀ then τ else IsometryEquiv.refl ℚ_[p]
  let Ψ : SpaceL1 n ℚ_[p] ≃ᵢ SpaceL1 n ℚ_[p] :=
    spaceL1MonomialIsometry (Equiv.refl (Fin n)) τVec
  have hΨ0 : IsCentredIsometry Ψ := by
    rw [isCentredIsometry_spaceL1MonomialIsometry_iff]
    intro i
    dsimp only [τVec]
    split_ifs
    · exact hτ0
    · exact IsCentredIsometry.refl ℚ_[p]
  have hΨ_i₀ : ∀ c : ℚ_[p], Ψ (PiLp.single 1 i₀ c) i₀ = τ c := fun c ↦ by
    rw [spaceL1MonomialIsometry_apply_coord]
    simp [τVec]
  have hnot_add : ∃ x y : SpaceL1 n ℚ_[p], Ψ (x + y) ≠ Ψ x + Ψ y := by
    refine ⟨PiLp.single 1 i₀ 1, PiLp.single 1 i₀ (-1), fun h ↦ hadd ?_⟩
    have hi := congrArg (fun z : SpaceL1 n ℚ_[p] ↦ z i₀) h
    rw [← PiLp.single_add, hΨ_i₀, PiLp.add_apply, hΨ_i₀, hΨ_i₀] at hi
    exact hi
  have hnot_smul : ∃ (c : ℚ_[p]) (x : SpaceL1 n ℚ_[p]), Ψ (c • x) ≠ c • Ψ x := by
    refine ⟨(p : ℚ_[p]), PiLp.single 1 i₀ 1, fun h ↦ hsmul ?_⟩
    have hi := congrArg (fun z : SpaceL1 n ℚ_[p] ↦ z i₀) h
    have hcs : (p : ℚ_[p]) • (PiLp.single 1 i₀ (1 : ℚ_[p]) : SpaceL1 n ℚ_[p]) =
        (PiLp.single 1 i₀ ((p : ℚ_[p]) * 1) : SpaceL1 n ℚ_[p]) := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp
      · simp [hj]
    rw [hcs, hΨ_i₀, PiLp.smul_apply, smul_eq_mul, hΨ_i₀] at hi
    exact hi
  refine ⟨hNA, inferInstance, not_isUltrametricDist_piLp_one hn, Ψ, hΨ0, hnot_add, hnot_smul, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨c, x, hcx⟩ := hnot_smul
  apply hcx
  rw [← hL, ← hL, L.map_smul]

end Papers.arxiv_2108_12400
